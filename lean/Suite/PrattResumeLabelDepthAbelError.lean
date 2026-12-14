import Suite.PrattResumeLabelDepthPrimitive
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
namespace Pratt
open Filter MeasureTheory Set
open scoped Interval
noncomputable section
set_option maxHeartbeats 600000

theorem pratt_label_depth_abel_error {u M : ℝ} (hu : 0<u) (hM : 0≤M)
    {z : ℂ} (hz : 0<z.re) {E : ℝ→ℂ}
    (hE : ∀ t∈Ioc 0 u,‖E t‖≤M) :
    ‖∫ t in (0:ℝ)..u,(t:ℂ)^(z-1)*E t‖ ≤ M*u^z.re/z.re := by
  have hInt : IntervalIntegrable (fun t : ℝ=>M*t^(z.re-1)) volume 0 u :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1<z.re-1)).const_mul M
  have hB : ∀ᵐ t : ℝ ∂volume.restrict (uIoc 0 u),
      ‖(t:ℂ)^(z-1)*E t‖≤M*t^(z.re-1) := by
    rw [uIoc_of_le hu.le,ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall (fun t ht=>?_ )
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ht.1,Complex.sub_re,Complex.one_re,mul_comm M]
    exact mul_le_mul_of_nonneg_left (hE t ht) (Real.rpow_nonneg ht.1.le _)
  refine (intervalIntegral.norm_integral_le_of_norm_le hB hInt).trans_eq ?_
  have hI : 0≤∫ t in (0:ℝ)..u,M*t^(z.re-1) :=
    intervalIntegral.integral_nonneg hu.le (fun t ht=>mul_nonneg hM (Real.rpow_nonneg ht.1 _))
  rw [abs_of_nonneg hI,intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : -1<z.re-1)),sub_add_cancel,
    Real.zero_rpow hz.ne',sub_zero,mul_div_assoc]

#print axioms pratt_label_depth_abel_error
end
end Pratt
