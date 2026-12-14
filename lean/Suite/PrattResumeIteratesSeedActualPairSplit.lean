import Suite.PrattResumeIteratesSeedSmallWeighted
import Suite.PrattResumeIteratesSeedLargeWeighted
import Suite.PrattResumeIteratesSeedFixedBonferroni

namespace Pratt
open scoped BigOperators
open Classical
noncomputable section
set_option maxHeartbeats 8000000

/-- Actual first-separation labels at one responsible root, summed
nonnegatively with arbitrary true prefix and path-suffix weights.
The unique product modulus puts every root into the short multiplier
or the large multiplier ledger, with only safe overcounting. -/
theorem pratt_seed_first_separation_actual_split (P M : ℕ) (ξ : ℝ)
    (U R : Finset ℕ) (w f : ℕ→ℝ)
    (hP : 0<P) (hM : M=⌊2*(P:ℝ)^ξ⌋₊)
    (hR : ∀ t∈R,t.Prime ∧ t≤2*P)
    (hw : ∀ p,0≤w p) (hf : ∀ t,0≤f t) :
    (∑ t∈R,∑ p∈U,∑ q∈U,if p≠q ∧ p∈(t-1).primeFactors ∧ q∈(t-1).primeFactors
      then w p*w q*f t else 0)≤
      (∑ m∈Finset.Icc 1 M,∑ p∈U,∑ q∈prattSeedSmallFirstSeparationChildren P m p U,
        w p*w q*f (m*p*q+1))+
      (∑ p∈U,∑ q∈U,∑ m∈prattSeedLargeFirstSeparationMultipliers P p q ξ,
        w p*w q*f (p*q*m+1)) := by
  let T := Finset.Icc 1 M
  let S (p q : ℕ) := T.filter (fun m=>q∈prattSeedSmallFirstSeparationChildren P m p U)
  let L (p q : ℕ) := prattSeedLargeFirstSeparationMultipliers P p q ξ
  let Root (p q : ℕ) := R.filter (fun t=>p≠q ∧ p∈(t-1).primeFactors ∧ q∈(t-1).primeFactors)
  let Map (p q m : ℕ) := p*q*m+1
  let G (p q t : ℕ) := w p*w q*f t
  have hSmall (p : ℕ) (hp : p∈U) (q : ℕ) (hq : q∈U) :
      (∑ t∈Root p q,G p q t)≤
        (∑ m∈S p q,G p q (Map p q m))+(∑ m∈L p q,G p q (Map p q m)) := by
    by_cases hE : (Root p q).Nonempty
    · obtain ⟨t0,ht0⟩ := hE
      obtain ⟨_,hpq,hpM,hqM⟩ := Finset.mem_filter.mp ht0
      have hp0 := (Nat.prime_of_mem_primeFactors hpM).pos
      have hq0 := (Nat.prime_of_mem_primeFactors hqM).pos
      have hInj : Function.Injective (Map p q) := by
        intro m n h
        change p*q*m+1=p*q*n+1 at h
        apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp0 hq0)
        omega
      have hCover : Root p q⊆(S p q∪L p q).image (Map p q) := by
        intro t ht
        obtain ⟨htR,hpq,hpDiv,hqDiv⟩ := Finset.mem_filter.mp ht
        obtain ⟨htP,htU⟩ := hR t htR
        obtain ⟨m,⟨hm,htM⟩,_⟩ := pratt_fixed_spread_divergent_parent_modulus htP hpDiv hqDiv hpq
        have hMap : Map p q m=t := by unfold Map; rw [htM]; ring
        refine Finset.mem_image.mpr ⟨m,?_,hMap⟩
        by_cases hmS : m≤M
        · apply Finset.mem_union_left
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_Icc.mpr ⟨hm,hmS⟩,?_⟩
          apply Finset.mem_filter.mpr
          rw [show m*p*q+1=t by exact htM.symm]
          exact ⟨hq,hpq,htP,htU⟩
        · apply Finset.mem_union_right
          have hP0 : (0:ℝ)<P := by exact_mod_cast hP
          have hmR : (P:ℝ)^ξ≤(m:ℝ) := by
            have H := Nat.lt_floor_add_one (2*(P:ℝ)^ξ)
            have HH : (M:ℝ)+1≤(m:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (lt_of_not_ge hmS))
            rw [←hM] at H
            linarith only [H,HH,Real.rpow_nonneg hP0.le ξ]
          have hmU : m≤2*P := by
            have H : m≤m*(p*q) := Nat.le_mul_of_pos_right m (Nat.mul_pos hp0 hq0)
            rw [show m*(p*q)=m*p*q by ring] at H
            omega
          apply Finset.mem_filter.mpr
          change _∧(P:ℝ)^ξ≤m ∧ (Map p q m).Prime ∧ Map p q m≤2*P
          rw [hMap]
          exact ⟨Finset.mem_Icc.mpr ⟨hm,hmU⟩,hmR,htP,htU⟩
      apply (Finset.sum_le_sum_of_subset_of_nonneg hCover (fun t _ _=>mul_nonneg (mul_nonneg (hw p) (hw q)) (hf t))).trans
      rw [Finset.sum_image hInj.injOn]
      have H := Finset.sum_union_inter (s₁:=S p q) (s₂:=L p q) (f:=fun m=>G p q (Map p q m))
      have H₀ : 0≤∑ m∈S p q ∩ L p q,G p q (Map p q m) := Finset.sum_nonneg (fun m _=>mul_nonneg (mul_nonneg (hw p) (hw q)) (hf (Map p q m)))
      linarith only [H,H₀]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hE,Finset.sum_empty]
      exact add_nonneg (Finset.sum_nonneg (fun m _=>mul_nonneg (mul_nonneg (hw p) (hw q)) (hf (Map p q m))))
        (Finset.sum_nonneg (fun m _=>mul_nonneg (mul_nonneg (hw p) (hw q)) (hf (Map p q m))))
  have hRswap :
    (∑ t∈R,∑ p∈U,∑ q∈U,if p≠q ∧ p∈(t-1).primeFactors ∧ q∈(t-1).primeFactors
      then w p*w q*f t else 0) =
    ∑ p∈U,∑ q∈U,∑ t∈Root p q,G p q t := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q hq
    rw [←Finset.sum_filter]
  rw [hRswap]
  have H := Finset.sum_le_sum (s:=U) (fun p hp=>Finset.sum_le_sum (s:=U) (fun q hq=>hSmall p hp q hq))
  simp_rw [Finset.sum_add_distrib] at H
  apply H.trans_eq
  congr 1
  · have hSsum (p q : ℕ) :
        (∑ m∈S p q,G p q (Map p q m))=
          ∑ m∈T,if q∈prattSeedSmallFirstSeparationChildren P m p U
            then w p*w q*f (m*p*q+1) else 0 := by
      unfold S
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro m _
      have hM' : Map p q m=m*p*q+1 := by unfold Map; ring
      simp only [G,hM']
    simp_rw [hSsum]
    calc
      _ = ∑ p∈U,∑ m∈T,∑ q∈U,if q∈prattSeedSmallFirstSeparationChildren P m p U
            then w p*w q*f (m*p*q+1) else 0 := by
        apply Finset.sum_congr rfl
        intro p hp
        exact Finset.sum_comm
      _ = ∑ m∈T,∑ p∈U,∑ q∈U,if q∈prattSeedSmallFirstSeparationChildren P m p U
            then w p*w q*f (m*p*q+1) else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro m hm
        apply Finset.sum_congr rfl
        intro p hp
        rw [←Finset.sum_filter]
        have hQ : U.filter (fun q=>q∈prattSeedSmallFirstSeparationChildren P m p U)=
            prattSeedSmallFirstSeparationChildren P m p U :=
          Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (Finset.filter_subset _ _))
        rw [hQ]

#print axioms pratt_seed_first_separation_actual_split
end
end Pratt

