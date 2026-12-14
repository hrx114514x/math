import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace QuantitativePratt
noncomputable section

/-- Both rates are fixed before the stage is selected. -/
theorem source_stage_rolling_loss_constants (eta θ : ℝ)
    (hη : 0 < eta) (hη1 : eta ≤ 1) (hθ : 0 < θ) (hθ1 : θ ≤ 1/2) :
    ∃ τ ρ : ℝ, 0 < τ ∧ 0 < ρ ∧ ρ ≤ 1 ∧ 2*(3*τ+72*ρ/eta) = θ := by
  refine ⟨θ/12,eta*θ/288,by positivity,by positivity,?_,?_⟩
  · have H := mul_le_mul_of_nonneg_right hη1 hθ.le
    linarith
  · field_simp
    ring

#print axioms source_stage_rolling_loss_constants
end
end QuantitativePratt
