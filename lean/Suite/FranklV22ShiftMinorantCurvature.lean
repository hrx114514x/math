import Suite.FranklV22ShiftKernelTail

namespace FranklV22ShiftMinorantCurvature
open Real Set FranklV22ShiftKernelJensen FranklV22ShiftKernelTail

theorem tangent_intercept (k z : ℝ) :
    kfun k z-z*K' k z= -log (1-z) := by
  unfold kfun K' FranklV22ShiftEntropyConcave.h
  ring

/-- Sign of the explicit numerator controlling curvature in the lower
square-root branch, on the entire region where the kernel is nonnegative. -/
theorem curvature_numerator {k z : ℝ} (hz : 0<z) (hz1 : z<1) (hK : 0≤kfun k z) :
    K' k z*(-log (1-z))-2*kfun k z/(1-z)≤0 := by
  have hp : 0<1-z := sub_pos.mpr hz1
  have hlog : 0≤ -log (1-z) := neg_nonneg.mpr (log_nonpos hp.le (by linarith))
  by_cases hS : K' k z≤0
  · exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg hS hlog).trans (by positivity))
  · have hd : -log (1-z)≤z/(1-z) := by
      have hh := log_le_sub_one_of_pos (inv_pos.mpr hp)
      rw [log_inv] at hh
      convert hh using 1
      field_simp [hp.ne']
    have hT := mul_le_mul_of_nonneg_left hd (le_of_not_ge hS)
    have hzK : z*K' k z≤kfun k z := by
      have hA := tangent_intercept k z
      linarith only [hA,hlog]
    have hU := div_le_div_of_nonneg_right hzK hp.le
    calc
      _ ≤ kfun k z/(1-z)-2*kfun k z/(1-z) := by
        rw [←mul_div_assoc,mul_comm (K' k z) z] at hT
        linarith only [hT,hU]
      _ ≤ 0 := by
        have hh := div_nonneg hK hp.le
        rw [mul_div_assoc]
        linarith only [hh]

end FranklV22ShiftMinorantCurvature
#print axioms FranklV22ShiftMinorantCurvature.curvature_numerator
