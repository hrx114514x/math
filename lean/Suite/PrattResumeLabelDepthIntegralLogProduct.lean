import Suite.PrattResumeLabelDepthIntegralLogProductSeries
import Mathlib.NumberTheory.ZetaValues
namespace Pratt
open MeasureTheory Set
open scoped BigOperators Classical Interval
noncomputable section

theorem pratt_label_depth_log_product_value :
   (∫ t : ℝ in (0:ℝ)..1,Real.log t*Real.log (1-t))=2-Real.pi^2/6 :=
  pratt_label_depth_log_product_series _ hasSum_zeta_two

theorem pratt_label_depth_log_product_complex_value :
   (∫ t : ℝ in (0:ℝ)..1,(Real.log t:ℂ)*(Real.log (1-t):ℂ))=((2-Real.pi^2/6:ℝ):ℂ) := by
  simp_rw [←Complex.ofReal_mul]
  have H := intervalIntegral.integral_ofReal (μ:=volume) (a:=0) (b:=1)
    (f:=fun t : ℝ=>Real.log t*Real.log (1-t))
  rw [pratt_label_depth_log_product_value] at H
  exact H

#print axioms pratt_label_depth_log_product_value
#print axioms pratt_label_depth_log_product_complex_value
end
end Pratt
