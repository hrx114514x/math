import Suite.FranklV10ScalarComplete
import Suite.FranklScalarThreeStrength

namespace FranklV10ThreeStrong
open Finset Real FranklPivotPrice FranklStrictPerturbation FranklScalarNoLocalMax
open scoped Classical
noncomputable section

/-- Lemma 2's original strengthened three-row case: when the terminal
coefficient is at least 1/2 both harmonic prices are fully linear. -/
theorem scalar_three_linear_prices (x c : ℕ → ℝ) (A : ℝ)
    (hA : 0<A) (hx : ∀ j<3, 0<x j) (ho : Antitone x)
    (hc : ∀ j<2, 0≤c j ∧ c j≤1) (hb : ∀ j<3, budget x c j ≤ A)
    (hd : 1/2 ≤ c 1) :
    ((∑ j ∈ range 3,log (x j))/3) + harmonic 1*c 0 + harmonic 2*c 1 ≤ log A := by
  by_cases h : 1/10 ≤ c 0
  · have hh := FranklV10ScalarComplete.scalar_all 3 x c A (by decide) hA hx ho hc hb
    unfold objective at hh
    norm_num [sum_range_succ] at hh ⊢
    have ht := charge_first3_linear h (hc 0 (by decide)).2
    have hh' := charge_terminal_linear (m := 3) (c := c 1) (by norm_num)
      ((show (1:ℝ)/3≤1/2 by norm_num).trans hd) (hc 1 (by decide)).2
    norm_num at hh'
    rw [ht,hh'] at hh
    unfold harmonic at hh ⊢
    norm_num at hh ⊢
    linarith
  · have h₁ := hb 0 (by decide)
    have h₂ := hb 1 (by decide)
    have h₃ := hb 2 (by decide)
    simp [budget,sum_range_succ] at h₁ h₂ h₃
    have hx₀ := hx 0 (by decide)
    have hx₁ := hx 1 (by decide)
    have hx₂ := hx 2 (by decide)
    have hM : 1≤A/(x 0) := (le_div_iff₀ hx₀).mpr (by simpa)
    have htail : max (x 1/x 0) (x 2/x 0+c 1*(x 1/x 0)) ≤ A/x 0-c 0 := by
      apply max_le
      · have hh := (div_le_div_iff_of_pos_right hx₀).mpr h₂
        rw [add_div,mul_div_cancel_right₀ _ hx₀.ne'] at hh
        linarith
      · have hh := (div_le_div_iff_of_pos_right hx₀).mpr h₃
        rw [add_div,add_div,mul_div_cancel_right₀ _ hx₀.ne',mul_div_assoc] at hh
        linarith
    have hlin := FranklScalarThreeStrength.strengthened_three_small_first hM
      (div_pos hx₁ hx₀) (div_pos hx₂ hx₀)
      (div_le_div_of_nonneg_right (ho (by decide : 1≤2)) hx₀.le)
      (hc 0 (by decide)).1 (le_of_not_ge h) hd (hc 1 (by decide)).2 htail
    rw [log_div hx₁.ne' hx₀.ne',log_div hx₂.ne' hx₀.ne',log_div hA.ne' hx₀.ne'] at hlin
    norm_num [sum_range_succ,harmonic]
    linarith

end
end FranklV10ThreeStrong
#print axioms FranklV10ThreeStrong.scalar_three_linear_prices
