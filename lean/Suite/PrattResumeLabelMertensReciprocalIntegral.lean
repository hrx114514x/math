import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

namespace Pratt
open MeasureTheory Set
open scoped Classical BigOperators Interval
noncomputable section
set_option maxHeartbeats 2200000

theorem pratt_label_integral_inverse_square (a b : ℝ) (ha : 0<a) (hab : a≤b) :
    ∫ t in a..b,1/t^2=1/a-1/b := by
  have H (t : ℝ) (ht : t∈Icc a b) :
      HasDerivAt (fun v : ℝ=>-v⁻¹) (1/t^2) t := by
    have h := hasDerivAt_inv (ha.trans_le ht.1).ne'
    simpa only [one_div,neg_neg] using h.neg
  have HC : ContinuousOn (fun v : ℝ=>1/v^2) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact continuousOn_const.div (continuous_pow 2).continuousOn (fun t ht=>pow_ne_zero _ (ha.trans_le ht.1).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht=>H t (by simpa only [uIcc_of_le hab] using ht))
    (HC.intervalIntegrable),one_div,one_div]
  ring

theorem pratt_label_integral_inverse_square_step (a b c w : ℝ) (ha : 0<a) (hab : a≤b) (hc : c≤b) :
    ∫ t in a..b,(Ici c).indicator (fun v=>w*(1/v^2)) t =
      w*(1/(max a c)-1/b) := by
  rw [intervalIntegral.integral_of_le hab,←MeasureTheory.integral_Icc_eq_integral_Ioc,
    MeasureTheory.integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici]
  have E : Ici c∩Icc a b=Icc (max a c) b := by
    ext t
    simp only [mem_inter_iff,mem_Ici,mem_Icc,max_le_iff]
    tauto
  rw [E,MeasureTheory.integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (max_le hab hc),
    intervalIntegral.integral_const_mul,pratt_label_integral_inverse_square _ _ (ha.trans_le (le_max_left _ _)) (max_le hab hc)]

#print axioms pratt_label_integral_inverse_square_step
end
end Pratt
