import Suite.FranklV22YZEarlyRawTransfer
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Complex.ExponentialBounds

namespace FranklS31Scale
open Real Finset
open FranklV22YZEarlyRawTransfer

private theorem log_quarter_upper : -log (3/4:ℝ) ≤ 287682073/1000000000 := by
  have H := abs_log_sub_add_sum_range_le (x:=(1/4:ℝ)) (by rw [abs_of_nonneg (by norm_num)]; norm_num) 17
  have K := (abs_le.mp H).1
  rw [abs_of_nonneg (by norm_num)] at K
  norm_num [Finset.sum_range_succ] at K ⊢
  linarith only [K]

private theorem log_eighth_upper : -log (7/8:ℝ) ≤ 133531393/1000000000 := by
  have H := abs_log_sub_add_sum_range_le (x:=(1/8:ℝ)) (by rw [abs_of_nonneg (by norm_num)]; norm_num) 12
  have K := (abs_le.mp H).1
  rw [abs_of_nonneg (by norm_num)] at K
  norm_num [Finset.sum_range_succ] at K ⊢
  linarith only [K]

/-- Directed log certificate for the actual .38880 S31 clock. -/
theorem actual_S31_scale_lower : (95773159/10000000:ℝ) ≤ histPrice+87125/100000 := by
  have L2 : (6931471803/10000000000:ℝ) ≤ log 2 := by
    have L := log_two_gt_d9.le
    norm_num at L ⊢
    exact L
  have log4 : log (1/4:ℝ) = -2*log 2 := by
    rw [show (1/4:ℝ)=((2:ℝ)^2)⁻¹ by norm_num,log_inv,log_pow]
    ring
  have log8 : log (1/8:ℝ) = -3*log 2 := by
    rw [show (1/8:ℝ)=((2:ℝ)^3)⁻¹ by norm_num,log_inv,log_pow]
    ring
  have A : sourceA ≤ 55159586/100000000 := by
    unfold sourceA
    apply (div_le_iff₀ (log_pos (by norm_num))).2
    rw [bitEntropy_eq_bin,bitEntropy_eq_bin,binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    unfold negMulLog
    rw [show (1:ℝ)-1/4=3/4 by norm_num,show (1:ℝ)-1/8=7/8 by norm_num,log4,log8]
    linarith only [log_quarter_upper,log_eighth_upper,L2]
  unfold histPrice sourceT sourceν sourceΓ sourceS
  norm_num
  linarith only [A]

end FranklS31Scale
#print axioms FranklS31Scale.actual_S31_scale_lower
