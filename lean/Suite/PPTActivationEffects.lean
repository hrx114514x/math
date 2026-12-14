import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Complex.Order
import Mathlib.Tactic

open scoped Matrix ComplexOrder BigOperators
namespace PPTActivationEffects

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq A]

def OrthogonalProjection (Q : Matrix A A ℂ) : Prop :=
  Q.IsHermitian ∧ Q * Q = Q

def IsExclusion (Q E : I → Matrix A A ℂ) : Prop :=
  (∀ i, (E i).PosSemidef) ∧ (∑ i, E i) = 1 ∧ (∀ i, E i * Q i = 0)

def complement (Q : Matrix A A ℂ) : Matrix A A ℂ := 1 - Q

omit [Fintype I] in
theorem complement_herm {Q : Matrix A A ℂ} (hQ : OrthogonalProjection Q) :
    (complement Q).IsHermitian := by
  unfold complement
  exact Matrix.isHermitian_one.sub hQ.1

omit [Fintype I] in
theorem complement_mul_vanish {Q : Matrix A A ℂ} (hQ : OrthogonalProjection Q) :
    complement Q * Q = 0 := by
  simp [complement, sub_mul, hQ.2]

omit [Fintype I] [DecidableEq A] in
theorem nonneg_smul {W : Matrix A A ℂ} (hW : W.PosSemidef)
    {p : ℝ} (hp : 0 ≤ p) : ((p:ℂ) • W).PosSemidef := by
  constructor
  · change ((p:ℂ) • W)ᴴ = (p:ℂ) • W
    rw [Matrix.conjTranspose_smul, hW.1]
    simp
  · intro x
    rw [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (by exact_mod_cast hp) (hW.2 x)

/-- Exact first-principles conversion of a positive solution to the sandwich
linear system into a POVM annihilating every prescribed projection. -/
theorem exclusion_of_positive_solution (Q : I → Matrix A A ℂ)
    (hQ : ∀ i, OrthogonalProjection (Q i))
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (W : Matrix A A ℂ) (hW : W.PosSemidef)
    (hsol : (∑ i, (p i:ℂ) • (complement (Q i) * W * complement (Q i))) = 1) :
    ∃ E, IsExclusion Q E := by
  let E := fun i => (p i:ℂ) • (complement (Q i) * W * complement (Q i))
  refine ⟨E,fun i => ?_,hsol,fun i => ?_⟩
  · apply nonneg_smul _ (hp i)
    have hherm := complement_herm (hQ i)
    simpa only [hherm.eq] using hW.mul_mul_conjTranspose_same (complement (Q i))
  · simp [E, smul_mul_assoc, mul_assoc, complement_mul_vanish (hQ i)]

#print axioms exclusion_of_positive_solution
end PPTActivationEffects
