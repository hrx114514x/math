import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.Pi
namespace PPTRank
open scoped BigOperators

/-- Each linear row combination remains in the ideal of the original
multivariate section equations. -/
theorem ideal_span_of_linear_equation_rows_le
    {I J R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    (T : (I→R)→ₗ[R](J→R)) (w : I→R) :
    Ideal.span (Set.range (T w))≤Ideal.span (Set.range w) := by
  classical
  let unit (i : I) : I→R := fun j => if j=i then 1 else 0
  have e : (∑ i,w i • unit i)=w := by
    funext j
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul,unit]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ h; simp [Ne.symm h]
    · simp
  apply Ideal.span_le.mpr
  rintro _ ⟨j,rfl⟩
  have H : T w j=∑ i,w i*T (unit i) j := by
    calc
      T w j = T (∑ i,w i • unit i) j := congrArg (fun z => T z j) e.symm
      _ = _ := by simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul]
  rw [H]
  exact Submodule.sum_mem _ (fun i _ => by
    rw [mul_comm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i,rfl⟩))

theorem ideal_span_invariant_under_invertible_equation_rows
    {I J R : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [CommRing R]
    (E : (I→R)≃ₗ[R](J→R)) (w : I→R) :
    Ideal.span (Set.range (E w))=Ideal.span (Set.range w) := by
  apply le_antisymm (ideal_span_of_linear_equation_rows_le E.toLinearMap w)
  have H := ideal_span_of_linear_equation_rows_le E.symm.toLinearMap (E w)
  change Ideal.span (Set.range (E.symm (E w)))≤_ at H
  rwa [E.symm_apply_apply] at H

#print axioms ideal_span_invariant_under_invertible_equation_rows
end PPTRank
