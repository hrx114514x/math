import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2500000

theorem pratt_label_model_log_square_dominated (G : ℝ) (hG : 0≤G) :
    ∀ᶠ U : ℝ in atTop,G*(Real.log U)^2≤Real.sqrt U := by
  have hT : Tendsto (fun U : ℝ=>U^(1/4:ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℝ),hT.eventually (eventually_ge_atTop (64*G))]
    with U hU hT'
  change 64*G≤U^(1/4:ℝ) at hT'
  have hUp : 0<U := by linarith
  have hL := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hUp (1/8:ℝ))
  rw [Real.log_rpow hUp] at hL
  have hLog : Real.log U≤8*U^(1/8:ℝ) := by linarith
  have hLog0 : 0≤Real.log U := Real.log_nonneg hU
  have HH : (Real.log U)^2≤64*U^(1/4:ℝ) := by
    have E := mul_le_mul hLog hLog hLog0 (by positivity : 0≤8*U^(1/8:ℝ))
    rw [show 8*U^(1/8:ℝ)*(8*U^(1/8:ℝ))=64*U^(1/4:ℝ) by
      calc
        _ = 64*(U^(1/8:ℝ)*U^(1/8:ℝ)) := by ring
        _ = _ := by rw [←Real.rpow_add hUp]; norm_num] at E
    simpa only [pow_two] using E
  calc
    _ ≤ G*(64*U^(1/4:ℝ)) := mul_le_mul_of_nonneg_left HH hG
    _ = (64*G)*U^(1/4:ℝ) := by ring
    _ ≤ U^(1/4:ℝ)*U^(1/4:ℝ) := mul_le_mul_of_nonneg_right hT' (by positivity)
    _ = _ := by rw [←Real.rpow_add hUp,Real.sqrt_eq_rpow]; norm_num

#print axioms pratt_label_model_log_square_dominated
end
end Pratt
