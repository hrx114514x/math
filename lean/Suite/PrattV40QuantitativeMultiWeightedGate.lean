import Suite.PrattV40QuantitativeMultiWeightedMoments

namespace QuantitativePratt
open scoped BigOperators
open Classical
noncomputable section

/-- Positive uniform gap for the variable-clock pivot once reciprocal
load and the same-prime / paid-bad-edge budgets are satisfied. -/
theorem multi_weighted_obstruction_gate {Ω I : Type*}
    (W A : Finset Ω) (F : Finset I) (ρ : Ω → ℝ) (z : Ω → I → ℝ) (u : I → ℝ)
    (S B : Finset (I × I)) (Smax Bmax : ℝ)
    (hρ : ∀ x ∈ W, 0 ≤ ρ x)
    (hz : ∀ x ∈ W, ∀ i ∈ F, z x i = 0 ∨ z x i = 1)
    (hu : ∀ i ∈ F, 0 ≤ u i)
    (hTot : ∑ x ∈ W,ρ x ≤ 1) (hAW : A ⊆ W)
    (hAvoid : ∀ x ∈ A, ∀ i ∈ F, z x i = 0)
    (hLo : 1/96 ≤ ∑ i ∈ F,u i) (hHi : ∑ i ∈ F,u i ≤ 6)
    (hSmax : Smax ≤ 1) (hBmax : Bmax ≤ 1)
    (hs : ∀ i ∈ F,
      |(∑ x ∈ W,ρ x*z x i)-(∑ x ∈ W,ρ x)*u i| ≤ u i/4)
    (hG : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → (i,j) ∉ S → (i,j) ∉ B →
      |(∑ x ∈ W, ρ x*z x i*z x j)-u j*(∑ x ∈ W,ρ x*z x i) -
        u i*(∑ x ∈ W,ρ x*z x j)+(∑ x ∈ W,ρ x)*u i*u j| ≤ u i*u j)
    (hS : (∑ i ∈ F, ∑ j ∈ F, if (i,j) ∈ S then ∑ x ∈ W,ρ x*z x i*z x j else 0) ≤ Smax)
    (hB : (∑ i ∈ F, ∑ j ∈ F, if (i,j) ∈ B then ∑ x ∈ W,ρ x*z x i*z x j else 0) ≤ Bmax) :
    (∑ x ∈ A,ρ x) ≤ 1-1/33554432 := by
  by_cases hw : 1/2 ≤ ∑ x ∈ W,ρ x
  · let Z := fun x => ∑ i ∈ F,z x i
    let U := ∑ i ∈ F,u i
    have h := multi_residue_moments_weighted W W F ρ z u S B Smax Bmax
      hρ hz hu hw hTot hs hG hS hB
    have hZ (x : Ω) (hx : x ∈ W) : 0 ≤ Z x := by
      apply Finset.sum_nonneg
      intro i hi
      rcases hz x hx i hi with h | h <;> simp [h]
    have hm : (1:ℝ)/384 ≤ ∑ x ∈ W,ρ x*(Z x) := by
      have H := h.1
      change U/4 ≤ _ at H
      change 1/96 ≤ U at hLo
      linarith
    have hK : (∑ x ∈ W,ρ x*(Z x)^2) ≤ 128 := by
      have H := h.2
      change _ ≤ 5*U/4+3*U^2+Smax+Bmax at H
      change U ≤ 6 at hHi
      change 1/96 ≤ U at hLo
      have hq : U^2 ≤ (6:ℝ)^2 := pow_le_pow_left₀ (by linarith) hHi _
      linarith
    have hh := finite_hit_mass W ρ Z (1/384) 128 (by norm_num) (by norm_num) hρ hZ hm hK
    let D := W.filter (fun x => 0 < Z x)
    have hAD : Disjoint A D := by
      apply Finset.disjoint_left.mpr
      intro x hx hd
      have hh' := (Finset.mem_filter.mp hd).2
      have hz' : Z x = 0 := Finset.sum_eq_zero (hAvoid x hx)
      rw [hz'] at hh'
      exact (lt_irrefl _ hh')
    have hU : A ∪ D ⊆ W := Finset.union_subset hAW (Finset.filter_subset _ _)
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hU (f := ρ) (fun x hx _ => hρ x hx)
    rw [Finset.sum_union hAD] at h1
    change (1/384:ℝ)^2/128 ≤ ∑ i ∈ D,ρ i at hh
    linarith
  · have hh := Finset.sum_le_sum_of_subset_of_nonneg hAW (f := ρ) (fun x hx _ => hρ x hx)
    linarith

#print axioms multi_weighted_obstruction_gate
end
end QuantitativePratt
