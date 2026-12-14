import Suite.RankV10PrimitivePencilKernel
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations

open scoped Matrix BigOperators Polynomial
namespace PPTRank
set_option maxHeartbeats 2300000

/-- Affine one-variable matrix pencil with literal coefficient matrices. -/
noncomputable def affinePolynomialPencil {I J : Type*} (U V : Matrix I J ℂ) : Matrix I J ℂ[X] :=
  Matrix.of fun i j => Polynomial.C (U i j) + Polynomial.X * Polynomial.C (V i j)

/-- The degree-n coefficient of the determinant of an n by n affine
pencil is the actual determinant of its leading coefficient matrix,
even when some entries or individual permutation terms have lower degree. -/
theorem affine_pencil_determinant_top_coefficient
    {J : Type*} [Fintype J] [DecidableEq J]
    (U V : Matrix J J ℂ) :
    (affinePolynomialPencil U V).det.coeff (Fintype.card J) = V.det := by
  classical
  rw [Matrix.det_apply',Matrix.det_apply',Polynomial.finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro s _
  have hcoeff (i j : J) : (affinePolynomialPencil U V i j).coeff 1 = V i j := by
    simp [affinePolynomialPencil,Polynomial.coeff_add,Polynomial.coeff_X_mul]
  have hdeg (i j : J) : (affinePolynomialPencil U V i j).natDegree ≤ 1 := by
    have h := Polynomial.natDegree_add_le (Polynomial.C (U i j))
      (Polynomial.X * Polynomial.C (V i j))
    have hh := Polynomial.natDegree_mul_le (p := (Polynomial.X : ℂ[X]))
      (q := Polynomial.C (V i j))
    dsimp [affinePolynomialPencil]
    simp only [Polynomial.natDegree_C,Polynomial.natDegree_X,add_zero] at hh
    exact h.trans (max_le_iff.mpr ⟨by simp,hh⟩)
  have hp := Polynomial.coeff_prod_of_natDegree_le
    (s := Finset.univ) (fun i => affinePolynomialPencil U V (s i) i) 1
    (fun i _ => hdeg (s i) i)
  simp only [Finset.card_univ,mul_one,hcoeff] at hp
  rw [show ((↑(↑(Equiv.Perm.sign s) : ℤ)) : ℂ[X]) =
    Polynomial.C ((↑(↑(Equiv.Perm.sign s) : ℤ)) : ℂ) by simp,
    Polynomial.coeff_C_mul,hp]

/-- Signed maximal minors of the literal tall matrix. -/
def signedTallMaximalMinors {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin n) R) : Fin (n+1) → R :=
  fun j => (-1:R)^(j:ℕ) * (A.submatrix j.succAbove id).det

/-- Signed maximal minors are an actual polynomial kernel row of the
transpose. Appending one already present column gives determinant zero. -/
theorem signed_tall_maximal_minors_kernel
    {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin (n+1)) (Fin n) R) :
    Aᵀ *ᵥ signedTallMaximalMinors A = 0 := by
  funext i
  let M := augmentColumn A (fun j => A j i)
  have hd : M.det = 0 := by
    apply Matrix.det_zero_of_column_eq (M := M) (show (0:Fin (n+1)) ≠ i.succ from (Fin.succ_ne_zero i).symm)
    intro j
    simp [M,augmentColumn]
  rw [Matrix.det_succ_column_zero] at hd
  change (∑ j : Fin (n+1), (-1 : R)^(j:ℕ) * A j i * (A.submatrix j.succAbove id).det) = 0 at hd
  change (∑ j : Fin (n+1), A j i * ((-1:R)^(j:ℕ) * (A.submatrix j.succAbove id).det)) = 0
  simpa only [mul_assoc,mul_left_comm] using hd

/-- A binary pencil full-rank at every finite parameter and at infinity
has a genuine primitive maximal-minor kernel vector, nonzero at degree
zero and nonzero in degree n. -/
theorem actual_binary_pencil_cofactors_are_primitive
    {n : ℕ} (U V : Matrix (Fin (n+1)) (Fin n) ℂ)
    (finite : ∀ z : ℂ, ∃ j : Fin (n+1), ((U+z•V).submatrix j.succAbove id).det ≠ 0)
    (infty : ∃ j : Fin (n+1), (V.submatrix j.succAbove id).det ≠ 0) :
    let f := signedTallMaximalMinors (affinePolynomialPencil U V)
    (∀ p : ℂ[X], Irreducible p → ∃ i, ¬ p ∣ f i) ∧
    (∃ i, (f i).coeff 0 ≠ 0) ∧ (∃ i, (f i).coeff n ≠ 0) := by
  dsimp only
  let A := affinePolynomialPencil U V
  let f := signedTallMaximalMinors A
  have hEval (z : ℂ) (j : Fin (n+1)) :
      (f j).eval z = (-1:ℂ)^(j:ℕ) * ((U+z•V).submatrix j.succAbove id).det := by
    change ((-1:ℂ[X])^(j:ℕ) * (A.submatrix j.succAbove id).det).eval z = _
    rw [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_neg,Polynomial.eval_one]
    congr 1
    change Polynomial.evalRingHom z (A.submatrix j.succAbove id).det = _
    rw [RingHom.map_det]
    congr 1
    apply Matrix.ext
    intro i k
    change Polynomial.eval z (Polynomial.C (U (j.succAbove i) k) +
      Polynomial.X * Polynomial.C (V (j.succAbove i) k)) = _
    simp only [Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X,Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,id_eq]
  have hNoZero (z : ℂ) : ∃ j, (f j).eval z ≠ 0 := by
    obtain ⟨j,hj⟩ := finite z
    refine ⟨j,?_⟩
    rw [hEval]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hj
  refine ⟨polynomial_vector_no_common_zero_primitive f hNoZero,?_,?_⟩
  · obtain ⟨j,hj⟩ := hNoZero 0
    exact ⟨j,by simpa only [Polynomial.coeff_zero_eq_eval_zero] using hj⟩
  · obtain ⟨j,hj⟩ := infty
    refine ⟨j,?_⟩
    change (((-1:ℂ[X])^(j:ℕ)) * (A.submatrix j.succAbove id).det).coeff n ≠ 0
    rw [show (-1 : ℂ[X])^(j:ℕ) = Polynomial.C ((-1:ℂ)^(j:ℕ)) by simp,
      Polynomial.coeff_C_mul]
    change (-1:ℂ)^(j:ℕ) * (affinePolynomialPencil (U.submatrix j.succAbove id)
      (V.submatrix j.succAbove id)).det.coeff n ≠ 0
    have he := affine_pencil_determinant_top_coefficient (U.submatrix j.succAbove id)
      (V.submatrix j.succAbove id)
    rw [Fintype.card_fin] at he
    rw [he]
    exact mul_ne_zero (by exact pow_ne_zero _ (by norm_num)) hj

#print axioms affine_pencil_determinant_top_coefficient
#print axioms signed_tall_maximal_minors_kernel
#print axioms actual_binary_pencil_cofactors_are_primitive
end PPTRank
