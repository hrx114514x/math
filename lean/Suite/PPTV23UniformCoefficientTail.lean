import Suite.PPTV23UniformLeadingForward
import Suite.PPTV23UniformMassSymmetry

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℝ

def coefficientMatrix (B₀ B₁ : I→I→ℝ) (k s : ℕ) : M :=
  Matrix.of (pathCoefficient B₀ B₁ (k+s) k)

theorem coefficientMatrix_pure_ordinary (B₀ B₁ : I→I→ℝ) (s : ℕ) :
    coefficientMatrix B₀ B₁ 0 s=(Matrix.of B₀)^s := by
  ext i j
  rw [←pathMass_actual_matrix]
  change pathCoefficient B₀ B₁ (0+s) 0 i j = _
  simp only [zero_add]
  induction s generalizing j with
  | zero => simp [pathCoefficient,pathMass]
  | succ s ih => simp [pathCoefficient,pathMass,ih]

theorem coefficientMatrix_pure_rare (B₀ B₁ : I→I→ℝ) (k : ℕ) :
    coefficientMatrix B₀ B₁ k 0=(Matrix.of B₁)^k := by
  ext i j
  rw [←pathMass_actual_matrix]
  change pathCoefficient B₀ B₁ (k+0) k i j = _
  simp only [add_zero]
  induction k generalizing j with
  | zero => simp [pathCoefficient,pathMass]
  | succ k ih =>
    rw [pathCoefficient,pathMass]
    have z (u : I) := pathCoefficient_zero_large B₀ B₁ k (k+1) i u (by omega)
    simp [z,ih]

theorem coefficientMatrix_step (B₀ B₁ : I→I→ℝ) (k s : ℕ) :
    coefficientMatrix B₀ B₁ (k+1) (s+1)=
      coefficientMatrix B₀ B₁ (k+1) s * Matrix.of B₀+
      coefficientMatrix B₀ B₁ k (s+1)*Matrix.of B₁ := by
  ext i j
  have ea : k+1+(s+1)=(k+1+s)+1 := by omega
  have eb : k+1+s=k+(s+1) := by omega
  simp only [coefficientMatrix,Matrix.of_apply,Matrix.add_apply,Matrix.mul_apply]
  rw [ea,pathCoefficient,eb]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro u _ <;> ring

/-- Exact decomposition on the final rare step and the subsequent unbroken
ordinary tail, keeping the literal full transition matrix, not a prefix
approximation. -/
theorem coefficientMatrix_last_rare (B₀ B₁ : I→I→ℝ) (k s : ℕ) :
    coefficientMatrix B₀ B₁ (k+1) s =
    ∑ h∈Finset.range (s+1), (coefficientMatrix B₀ B₁ k (s-h)*Matrix.of B₁)*(Matrix.of B₀)^h := by
  induction s with
  | zero => simp [coefficientMatrix_pure_rare,pow_succ]
  | succ s ih =>
    rw [coefficientMatrix_step,ih,Matrix.sum_mul]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero,pow_zero,Matrix.mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro h hh
    have hh' := Finset.mem_range.mp hh
    have sub : s+1-(h+1)=s-h := by omega
    rw [sub,pow_succ,Matrix.mul_assoc]

#print axioms coefficientMatrix_last_rare
end
end LeanSuite.PPTSlot
