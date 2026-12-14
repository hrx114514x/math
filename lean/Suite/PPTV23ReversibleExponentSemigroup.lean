import Suite.PPTV23ReversibleExponentCPTP

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Matrix.L2OpNorm
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K]
local notation "M" => Matrix K K ℂ
local notation "E" => M→ₗ[ℂ]M
local notation "C" => Matrix (K×K) (K×K) ℂ

theorem expGenerator_comp (L : E) (s t : ℝ) :
    expGenerator L (s+t)=(expGenerator L s).comp (expGenerator L t) := by
  have c : Commute (s•superMatrix L) (t•superMatrix L) := by
    unfold Commute SemiconjBy
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm s t]
  unfold expGenerator
  rw [add_smul, NormedSpace.exp_add_of_commute c,map_mul]
  rfl

theorem expGenerator_zero (L : E) : expGenerator L 0=LinearMap.id := by
  simp [expGenerator]
  rfl

theorem expGenerator_continuous (L : E) :
    Continuous (fun t : ℝ => PPTChoi.choi (expGenerator L t)) := by
  have cc := LinearMap.continuous_of_finiteDimensional (superMatrixChoi : C→ₗ[ℂ]C)
  exact cc.comp (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))

#print axioms expGenerator_comp
#print axioms expGenerator_continuous
end
end LeanSuite.PPTSlot
