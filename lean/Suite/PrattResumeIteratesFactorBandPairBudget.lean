import Suite.PrattResumeIteratesFactorBandInteger
import Suite.PrattResumePressureExplicitInputs

namespace Pratt
open scoped BigOperators
open Classical
noncomputable section
set_option maxHeartbeats 5000000

/-- Each squarefree product of two distinct band primes is counted
at most twice in an ordered sum. This is the combinatorial step
needed to apply one genuine BV modulus error budget. -/
theorem pratt_factor_band_ordered_pair_budget (P : Finset ℕ) (D : ℕ) (e : ℕ→ℝ)
    (hP : ∀ q∈P,q.Prime) (he : ∀ d,0≤e d)
    (hQ : ∀ q∈P,∀ r∈P,q≠r→q*r≤D) :
    (∑ q∈P,∑ r∈P,if q=r then 0 else e (q*r))≤
      2*(∑ d∈Finset.Icc 2 D,e d) := by
  let B := P.product P
  let L := B.filter (fun z : ℕ×ℕ=>z.1<z.2)
  let R := B.filter (fun z : ℕ×ℕ=>z.2<z.1)
  let f (z : ℕ×ℕ) := e (z.1*z.2)
  have hDis : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro z hL hR
    exact (not_lt_of_ge (Finset.mem_filter.mp hR).2.le) (Finset.mem_filter.mp hL).2
  have hsums : (∑ z∈L,f z)=∑ z∈R,f z := by
    apply Finset.sum_nbij Prod.swap
    · intro z hz
      obtain ⟨hProd,hlt⟩ := Finset.mem_filter.mp hz
      obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hProd
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h₂,h₁⟩,hlt⟩
    · exact fun x _ y _ h=>by simpa using congrArg Prod.swap h
    · intro z hz
      obtain ⟨hProd,hlt⟩ := Finset.mem_filter.mp hz
      obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hProd
      exact ⟨z.swap,Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h₂,h₁⟩,hlt⟩,by simp⟩
    · intro z _
      simp [f,Nat.mul_comm]
  have hPairEq : (∑ q∈P,∑ r∈P,if q=r then 0 else e (q*r))=∑ z∈L∪R,f z := by
    let B' := B.filter (fun z : ℕ×ℕ=>z.1≠z.2)
    have h1 : (∑ q∈P,∑ r∈P,if q=r then 0 else e (q*r)) =
        ∑ z∈B,if z.1≠z.2 then f z else 0 := by
      change _ = ∑ z∈P ×ˢ P,if z.1≠z.2 then f z else 0
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro r _
      by_cases h : q=r <;> simp [h,f]
    rw [h1,←Finset.sum_filter]
    congr 1
    ext z
    simp only [B,L,R,Finset.mem_filter,Finset.mem_union,Finset.mem_product]
    constructor
    · intro h
      rcases lt_or_gt_of_ne h.2 with hlt|hlt
      · exact Or.inl ⟨h.1,hlt⟩
      · exact Or.inr ⟨h.1,hlt⟩
    · rintro (⟨h,h'⟩|⟨h,h'⟩)
      · exact ⟨h,h'.ne⟩
      · exact ⟨h,h'.ne.symm⟩
  have hInj : Set.InjOn (fun z : ℕ×ℕ=>z.1*z.2) (↑L) := by
    rintro ⟨p,q⟩ hp ⟨r,s⟩ hr H
    have hp' := Finset.mem_filter.mp hp
    have hr' := Finset.mem_filter.mp hr
    have hpq := Finset.mem_product.mp hp'.1
    have hrs := Finset.mem_product.mp hr'.1
    have hPp := hP p hpq.1
    have hPr := hP r hrs.1
    have hPs := hP s hrs.2
    change p*q=r*s at H
    have hd : p∣r*s := by rw [←H]; exact dvd_mul_right p q
    rcases hPp.dvd_mul.mp hd with hrp|hsp
    · have pe := (Nat.prime_dvd_prime_iff_eq hPp hPr).mp hrp
      subst r
      have qe : q=s := Nat.eq_of_mul_eq_mul_left hPp.pos H
      subst s
      rfl
    · have pe := (Nat.prime_dvd_prime_iff_eq hPp hPs).mp hsp
      subst s
      have qe : q=r := Nat.eq_of_mul_eq_mul_left hPp.pos (H.trans (Nat.mul_comm _ _))
      subst r
      exact (not_lt_of_ge hp'.2.le hr'.2).elim
  have hMap : (L.image (fun z : ℕ×ℕ=>z.1*z.2))⊆Finset.Icc 2 D := by
    intro d hd
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hzB,hlt⟩ := Finset.mem_filter.mp hz
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hzB
    exact Finset.mem_Icc.mpr ⟨(hP z.1 h₁).two_le.trans
      (Nat.le_mul_of_pos_right _ (hP z.2 h₂).pos),hQ z.1 h₁ z.2 h₂ hlt.ne⟩
  rw [hPairEq,Finset.sum_union hDis,←hsums,←two_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have HH := Finset.sum_le_sum_of_subset_of_nonneg hMap (fun p _ _=>he p)
  rwa [Finset.sum_image (fun p hp q hq h=>hInj hp hq h)] at HH

#print axioms pratt_factor_band_ordered_pair_budget
end
end Pratt
