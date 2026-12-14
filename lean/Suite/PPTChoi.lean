import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic

open scoped Matrix BigOperators
namespace PPTChoi

variable {F A B C : Type*} [Field F]
variable [DecidableEq A] [DecidableEq B] [DecidableEq C] [Fintype B]

/-- Input-first Choi matrix. Both output and input indices are shown explicitly. -/
def choi (G : Matrix A A F →ₗ[F] Matrix B B F) : Matrix (A × B) (A × B) F :=
  Matrix.of fun i j => G (Matrix.stdBasisMatrix i.1 j.1 1) i.2 j.2

/-- Action of the entry-dual of (G) on the input factor of the Choi matrix. -/
def pullInput (G : Matrix A A F →ₗ[F] Matrix B B F)
    (J : Matrix (B × C) (B × C) F) : Matrix (A × C) (A × C) F :=
  Matrix.of fun i j =>
    ∑ a : B, ∑ b : B, G (Matrix.stdBasisMatrix i.1 j.1 1) a b * J (a,i.2) (b,j.2)

private theorem scaled_unit (a b : B) (x : F) :
    Matrix.stdBasisMatrix a b x = x • Matrix.stdBasisMatrix a b 1 := by
  ext i j
  simp only [Matrix.stdBasisMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp_all

/-- Exact Choi composition identity. The entry-dual is the transpose-conjugated
Hilbert--Schmidt adjoint for Hermiticity-preserving complex linear maps. -/
theorem choi_comp (G : Matrix A A F →ₗ[F] Matrix B B F)
    (H : Matrix B B F →ₗ[F] Matrix C C F) :
    choi (H.comp G) = pullInput G (choi H) := by
  ext i j
  let x := G (Matrix.stdBasisMatrix i.1 j.1 1)
  change H x i.2 j.2 = ∑ a : B, ∑ b : B, x a b * H (Matrix.stdBasisMatrix a b 1) i.2 j.2
  conv_lhs => rw [Matrix.matrix_eq_sum_stdBasisMatrix x]
  simp only [map_sum, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [scaled_unit a b (x a b), map_smul, Matrix.smul_apply, smul_eq_mul]

#print axioms choi_comp
end PPTChoi
