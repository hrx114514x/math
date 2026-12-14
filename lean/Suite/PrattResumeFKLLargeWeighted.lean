import Suite.PrattResumeFKLActualMatrix
import Suite.PrattResumeFKLActualWalk
import Suite.PrattResumeTinyFrontierLength

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000

def prattFKLWordWeight (s : ℝ) (w : List ℕ) : ℝ :=
  (w.map (fun m : ℕ=>(m:ℝ)^(-s))).prod

/-- For every fixed s>1, true prime-chain words have a uniformly
    bounded total multiplicative weight from each prime starting
    above the fixed small-prime cutoff. -/
theorem pratt_fkl_large_start_weight (s : ℝ) (hs : 1<s) :
    ∃ y : ℕ,2≤y ∧ ∃ A : ℝ,0<A ∧ ∀ q : ℕ, q.Prime → y<q →
      ∀ E : Finset (List ℕ),
        (∀ w∈E,(∀ m∈w,2≤m) ∧ ∀ i ≤ w.length,(readPrimePath q (w.take i)).Prime) →
        ∑ w∈E,prattFKLWordWeight s w≤A := by
  classical
  obtain ⟨y,hy,ρ,hρ,hρ₁,hRow⟩:=pratt_fkl_actual_matrix_row s hs
  let P := cutoffPrimes y
  letI : ∀ p : ↥P,Fact p.val.Prime := fun p=>⟨(Finset.mem_filter.mp p.prop).2⟩
  let A := (Fintype.card (PrattFKLState P):ℝ)/(1-ρ)
  have hA : 0<A := by
    have hCard : 0<Fintype.card (PrattFKLState P) := Fintype.card_pos_iff.mpr ⟨fun _=>1⟩
    exact div_pos (by exact_mod_cast hCard) (sub_pos.mpr hρ₁)
  refine ⟨y,hy,A,hA,fun q hq hqY E hE=>?_⟩
  let S := E.biUnion List.toFinset
  let M := prattFKLMatrix P S s
  let w (m : ℕ) := (m:ℝ)^(-s)
  have hw (m : ℕ) : 0≤w m := Real.rpow_nonneg (by positivity : 0≤(m:ℝ)) _
  let a : PrattFKLState P := prattFKLStateOfNat q
  let b (l : List ℕ) : PrattFKLState P := prattFKLStateOfNat (readPrimePath q l)
  let N := E.sup List.length+1
  have hsM (m : ℕ) (hm : m∈S) : 2≤m := by
    obtain ⟨l,hl,hm⟩:=Finset.mem_biUnion.mp hm
    exact (hE l hl).1 m (List.mem_toFinset.mp hm)
  have hM : ∀ b a,0≤M b a := pratt_fkl_matrix_nonnegative _ _ _
  have hR : ∀ b, (∑ a,M b a)≤ρ := hRow S hsM
  have hF (l : List ℕ) (hl : l∈E) :
      l.reverse∈prattFKLWalkWords S (prattFKLRowMatch P) l.length (b l) a := by
    apply pratt_fkl_actual_word_membership
    · intro m hm
      exact Finset.mem_biUnion.mpr ⟨l,hl,List.mem_toFinset.mpr hm⟩
    · intro i hi p hp
      have hp' := Finset.mem_filter.mp hp
      have hpY := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp'.1)
      intro H
      have HR : q≤readPrimePath q (l.take i) := by
        have H := primePath_doubling (l.take i) q fun m hm=>(hE l hl).1 m (List.mem_of_mem_take hm)
        have H₁ : q≤(2:ℕ)^(l.take i).length*q := by
          simpa only [one_mul] using Nat.mul_le_mul_right q
            (show 1≤(2:ℕ)^(l.take i).length from Nat.one_le_iff_ne_zero.mpr (by positivity))
        exact H₁.trans H
      have H' := (Nat.dvd_prime ((hE l hl).2 i hi)).mp H
      rcases H' with E₁|E₂
      · exact hp'.2.ne_one E₁
      · omega
  have hCount (n : ℕ) (c : PrattFKLState P) :
      ∑ l∈(E.filter fun l=>l.length=n).filter (fun l=>b l=c),prattFKLWordWeight s l ≤
        fklMatrixWalk M n c a := by
    let E₀ := (E.filter fun l=>l.length=n).filter (fun l=>b l=c)
    have Hsub : E₀.image List.reverse⊆prattFKLWalkWords S (prattFKLRowMatch P) n c a := by
      intro l hl
      obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hl
      obtain ⟨hv1,Hc⟩:=Finset.mem_filter.mp hv
      obtain ⟨hvE,hn⟩:=Finset.mem_filter.mp hv1
      have H := hF v hvE
      rwa [hn,Hc] at H
    change (∑ l∈E₀,(l.map w).prod)≤_
    calc
      _ = ∑ l∈E₀.image List.reverse,(l.map w).prod := by
        rw [Finset.sum_image (fun x _ y _ E=>List.reverse_inj.mp E)]
        simp [List.map_reverse,List.prod_reverse]
      _ ≤ ∑ l∈prattFKLWalkWords S (prattFKLRowMatch P) n c a,(l.map w).prod :=
        Finset.sum_le_sum_of_subset_of_nonneg Hsub (fun l _ _=>fkl_word_weight_nonneg w hw l)
      _ ≤ _ := pratt_fkl_walk_word_mass S (prattFKLRowMatch P) w hw n c a
  have HN : ∀ l∈E,l.length∈Finset.range N := fun l hl=>Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Finset.le_sup (f:=List.length) hl))
  rw [← Finset.sum_fiberwise_of_maps_to HN (prattFKLWordWeight s)]
  calc
    _ ≤ ∑ n∈Finset.range N,∑ c,fklMatrixWalk M n c a := by
      apply Finset.sum_le_sum
      intro n hn
      rw [← Finset.sum_fiberwise_of_maps_to
        (show ∀ l∈E.filter (fun l=>l.length=n),b l∈(Finset.univ : Finset (PrattFKLState P)) from fun _ _=>Finset.mem_univ _)]
      exact Finset.sum_le_sum (fun c _=>hCount n c)
    _ ≤ _ := fkl_finite_column_walk_mass_bound M hM ρ hρ hρ₁ hR a N

#print axioms pratt_fkl_large_start_weight
end
end Pratt
