import Suite.PPTV24FastResetProperties
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace LeanSuite.PPTSlot
open scoped Matrix Matrix.L2OpNorm ComplexOrder
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K]
local notation "M" => Matrix K K ℂ
local notation "E" => M→ₗ[ℂ]M
local notation "C" => Matrix (K×K) (K×K) ℂ
local notation "J" => PPTChoi.choi

/-- Taking the derivative of the actual Choi matrices specifies a
unique finite linear generator. -/
def HasChoiGenerator (U : ℝ→E) (G : E) : Prop :=
  HasDerivAt (fun t=>J (U t)) (J G) 0

theorem expGenerator_has_choiGenerator (G : E) :
    HasChoiGenerator (expGenerator G) G := by
  let L : C →L[ℝ] C := ((superMatrixChoi : C→ₗ[ℂ]C).restrictScalars ℝ).toContinuousLinearMap
  have E0 := hasDerivAt_exp_smul_const (𝕂:=ℝ) (superMatrix G) 0
  have E1 : HasDerivAt (fun t : ℝ => NormedSpace.exp ℝ (t•superMatrix G))
      (superMatrix G) 0 := by
    simpa only [zero_smul,NormedSpace.exp_zero,one_mul] using E0
  have H := L.hasFDerivAt.comp_hasDerivAt 0 E1
  change HasDerivAt (fun t => superMatrixChoi (NormedSpace.exp ℝ (t•superMatrix G)))
    (superMatrixChoi (superMatrix G)) 0 at H
  rw [superMatrixChoi_actual G] at H
  have Eq : (fun t : ℝ => superMatrixChoi (NormedSpace.exp ℝ (t•superMatrix G))) =
      fun t => J (expGenerator G t) := by
    funext t
    rw [expGenerator,←superMatrixChoi_actual,AlgEquiv.apply_symm_apply]
  rw [Eq] at H
  exact H

private def hsAdjointChoiCLM : C→L[ℝ]C :=
  LinearMap.toContinuousLinearMap ({
    toFun := hsAdjointChoi
    map_add' := by
      intro X Y
      ext i j
      simp [hsAdjointChoi,swapParties,Matrix.add_apply]
    map_smul' := by
      intro a X
      ext i j
      simp [hsAdjointChoi,swapParties,Matrix.smul_apply,Complex.real_smul] } : C→ₗ[ℝ]C)

/-- Reversibility of the actual time maps gives the source's
Hilbert--Schmidt self-adjointness of their infinitesimal generator,
once the derivative of this very curve has been established. -/
theorem choiGenerator_selfAdjoint (U : ℝ→E) (G : E)
    (hD : HasChoiGenerator U G) (hU : ∀ t,HSSelfAdjoint (U t)) :
    HSSelfAdjoint G := by
  let L : C→L[ℝ]C := hsAdjointChoiCLM
  have D := L.hasFDerivAt.comp_hasDerivAt 0 hD
  change HasDerivAt ((fun X : C => hsAdjointChoi X)∘(fun t=>J (U t)))
    (hsAdjointChoi (J G)) 0 at D
  have eqC : ((fun X : C=>hsAdjointChoi X)∘(fun t=>J (U t)))=fun t=>J (U t) :=
    funext fun t=>hs_choi_symmetric_full _ (hU t)
  rw [eqC] at D
  exact choi_hsSymmetric_selfAdjoint _ (D.unique hD)

#print axioms expGenerator_has_choiGenerator
#print axioms choiGenerator_selfAdjoint
end
end LeanSuite.PPTSlot
