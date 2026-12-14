import Suite.RankV10DistinctLineRootBudget
import Suite.RankV10ActualAffinePencilZeroLocus
import Mathlib.Algebra.Polynomial.BigOperators

namespace PPTRank
open scoped Matrix Polynomial BigOperators
set_option maxHeartbeats 2500000

private theorem one_variable_linear_pencil_minor_degree {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℂ) :
    (affinePolynomialPencil U V).det.natDegree ≤ n := by
  classical
  rw [Matrix.det_apply']
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e _
  have hsign : (↑(↑(Equiv.Perm.sign e) : ℤ) : ℂ[X]).natDegree = 0 := by
    rw [show (↑(↑(Equiv.Perm.sign e) : ℤ) : ℂ[X]) =
      Polynomial.C (↑(↑(Equiv.Perm.sign e) : ℤ) : ℂ) by simp,Polynomial.natDegree_C]
  apply (Polynomial.natDegree_mul_le).trans
  rw [hsign,zero_add]
  apply (Polynomial.natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ i : Fin n, 1 := by
      apply Finset.sum_le_sum
      intro i _
      apply (Polynomial.natDegree_add_le _ _).trans
      refine max_le_iff.mpr ⟨by simp [affinePolynomialPencil],?_⟩
      exact Polynomial.natDegree_mul_le.trans (by simp)
    _ = n := by simp

private theorem restrict_pencil_affine_line_is_univariate
    {B F I J : Type*} [AddCommGroup B] [Module ℂ B] [AddCommGroup F] [Module ℂ F]
    [Fintype I] [DecidableEq I] [Finite J]
    (b : Basis I ℂ B) (f : Basis J ℂ F) (T U V : B →ₗ[ℂ] F) (u v : Fin 2 → ℂ) :
    (affineCoordinatePencil b f T U V).map (restrictAffineLinePolynomial u v) =
      affinePolynomialPencil (LinearMap.toMatrix b f (T+u 0 • U+u 1 • V))
        (LinearMap.toMatrix b f (v 0 • U+v 1 • V)) := by
  apply Matrix.ext
  intro i j
  simp only [affineCoordinatePencil,affinePolynomialPencil,Matrix.of_apply,Matrix.map_apply,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,map_add,map_mul,restrictAffineLinePolynomial,
    MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',LinearMap.toMatrix_apply,LinearMap.add_apply,
    LinearMap.smul_apply,map_smul,Finsupp.add_apply,Finsupp.smul_apply]
  ring

/-- Source line inequality: the sum of actual nullities over any
finite list of distinct points of one affine line is at most n.
The needed nonzero restriction is guaranteed by a full-rank
slice on that line, as furnished by a finite old zero locus. -/
theorem actual_affine_pencil_line_nullity_sum_le
    {B F J : Type*} [Fintype J] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup F] [Module ℂ F] {n : ℕ}
    (b : Basis (Fin n) ℂ B) (f : Basis (Fin (n+1)) ℂ F)
    (T U V : B →ₗ[ℂ] F) (u v : Fin 2 → ℂ)
    (t₀ : ℂ)
    (hfull : Function.Injective (T+(u+t₀ • v) 0 • U+(u+t₀ • v) 1 • V))
    (x : J → ℂ) (hx : Function.Injective x) :
    (∑ j, Module.finrank ℂ (LinearMap.ker (T+(u+x j • v) 0 • U+(u+x j • v) 1 • V))) ≤ n := by
  classical
  let A := affineCoordinatePencil b f T U V
  obtain ⟨j,hj⟩ := injective_tall_matrix_has_actual_nonzero_maximal_minor _
    (matrix_of_injective_map_injective_mulVec b f _ hfull)
  let D := (A.submatrix j.succAbove id).det
  have hD (x : ℂ) : (restrictAffineLinePolynomial u v D).eval x =
      (((A.map (MvPolynomial.eval (u+x • v))).submatrix j.succAbove id).det) := by
    rw [eval_restrict_affine_line_polynomial]
    change MvPolynomial.eval (u+x • v) (A.submatrix j.succAbove id).det = _
    rw [RingHom.map_det]
    rfl
  have hs : restrictAffineLinePolynomial u v D ≠ 0 := by
    intro H
    have he := hD t₀
    rw [H,Polynomial.eval_zero,affine_coordinate_pencil_evaluates_to_slice] at he
    exact hj he.symm
  have hm : D ∈ signedMaximalMinorIdeal A := by
    have H : (-1 : MvPolynomial (Fin 2) ℂ)^(j:ℕ) * D ∈ signedMaximalMinorIdeal A :=
      Ideal.subset_span ⟨j,rfl⟩
    have hh := (signedMaximalMinorIdeal A).mul_mem_left ((-1 : MvPolynomial (Fin 2) ℂ)^(j:ℕ)) H
    rwa [← mul_assoc,← pow_add,← two_mul,pow_mul,neg_one_sq,one_pow,one_mul] at hh
  let k (j : J) := Module.finrank ℂ (LinearMap.ker (T+(u+x j • v) 0 • U+(u+x j • v) 1 • V))
  have hlow (j : J) : D ∈ (affineJetPointIdeal (u+x j • v))^(k j) := by
    have H := maximal_minor_ideal_le_affine_point_power_of_kernel A (u+x j • v) hm
    dsimp only [A] at H
    rw [affine_coordinate_pencil_evaluates_to_slice,← actual_slice_nullity_eq_matrix_nullity] at H
    exact H
  have hsum := distinct_affine_line_orders_le_restriction_degree u v x hx k D hs hlow
  apply hsum.trans
  change (restrictAffineLinePolynomial u v (A.submatrix j.succAbove id).det).natDegree ≤ n
  rw [RingHom.map_det]
  change (((A.map (restrictAffineLinePolynomial u v)).submatrix j.succAbove id).det).natDegree ≤ n
  rw [restrict_pencil_affine_line_is_univariate]
  exact one_variable_linear_pencil_minor_degree _ _

#print axioms actual_affine_pencil_line_nullity_sum_le
end PPTRank
