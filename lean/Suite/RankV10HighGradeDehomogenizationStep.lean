import Suite.RankV10NoInfinityPowers

open scoped BigOperators
namespace PPTRank
set_option maxHeartbeats 2000000

open MvPolynomial

/-- Multiplication by the homogenizing variable shifts the exact
homogeneous component by one. -/
theorem homogeneous_component_succ_mul_variable
    {I : Type*} (i : I) (d : ℕ) (q : MvPolynomial I ℂ) :
    homogeneousComponent (d+1) (X i * q) = X i * homogeneousComponent d q := by
  classical
  ext v
  rw [coeff_homogeneousComponent,coeff_X_mul',coeff_X_mul']
  by_cases hv : i ∈ v.support
  · have hle : Finsupp.single i 1 ≤ v :=
      Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv))
    have he : v.degree = (v-Finsupp.single i 1).degree + 1 := by
      conv_lhs => rw [← tsub_add_cancel_of_le hle,Finsupp.degree_add,Finsupp.degree_single]
    rw [if_pos hv,if_pos hv,coeff_homogeneousComponent,he]
    simp only [Nat.add_right_cancel_iff]
  · simp [hv]

/-- In high degrees, if adding the homogenizing variable to a graded
ideal leaves only the origin, every homogeneous polynomial is a
multiple of that variable modulo the graded ideal. This is actual
eventual surjectivity of the graded quotient transition, before
identifying the direct limit with affine local intersection lengths. -/
theorem origin_only_at_infinity_gives_high_grade_surjective_step
    {I : Type*} [Fintype I] (i : I) (J : Ideal (MvPolynomial I ℂ))
    (hJ : ∀ q ∈ J, ∀ m, homogeneousComponent m q ∈ J)
    (hInf : zeroLocus (J ⊔ Ideal.span {X i}) ⊆ ({0}:Set (I → ℂ))) :
    ∃ N : ℕ, ∀ (d : ℕ), N ≤ d → ∀ p : MvPolynomial I ℂ, p.IsHomogeneous (d+1) →
      ∃ q r : MvPolynomial I ℂ, q ∈ J ∧ q.IsHomogeneous (d+1) ∧
        r.IsHomogeneous d ∧ p = q + X i * r := by
  classical
  obtain ⟨e,he⟩ := origin_only_zero_locus_contains_coordinate_powers
    (J ⊔ Ideal.span {X i}) hInf
  refine ⟨∑ i, e i,fun d hd p hp => ?_⟩
  have h : p ∈ J ⊔ Ideal.span {X i} :=
    coordinate_powers_force_high_homogeneous_membership
      (J ⊔ Ideal.span {X i}) e he (d+1) (by omega) p hp
  obtain ⟨q,hq,s,hs,heq⟩ := Submodule.mem_sup.mp h
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp hs
  refine ⟨homogeneousComponent (d+1) q,homogeneousComponent d r,
    hJ q hq _,homogeneousComponent_isHomogeneous _ _,homogeneousComponent_isHomogeneous _ _,?_⟩
  have hh := congrArg (homogeneousComponent (d+1)) heq
  rw [hr,map_add,homogeneous_component_succ_mul_variable,homogeneousComponent_of_mem hp] at hh
  simpa only [if_pos rfl] using hh.symm

#print axioms homogeneous_component_succ_mul_variable
#print axioms origin_only_at_infinity_gives_high_grade_surjective_step
end PPTRank
