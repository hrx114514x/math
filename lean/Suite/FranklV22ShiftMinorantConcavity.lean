import Suite.FranklV22ShiftMinorantD2
import Suite.FranklV22ShiftActualMinorant
import Mathlib.Analysis.Convex.Deriv

namespace FranklV22ShiftMinorantConcavity
open Set Real FranklV22ShiftMinorantD2 FranklV22ShiftKernelJensen FranklV22ShiftKernelTail
open FranklV22ShiftActualMinorant FranklV22ShiftMinorantCurvature

theorem lower_concave {k t a : ℝ} (ha : 0<a) (ha1 : a<1) (ht : 0<t)
    (hroot : kfun k (a*a)=t^2) : ConcaveOn ℝ (Icc 0 a) (lowerFn k t) := by
  have hpos (x : ℝ) (hx : x∈Ioo 0 a) : 0<kfun k (x*x) := by
    have hd : 0<a*a := mul_pos ha ha
    have hb : 0<x*x/(a*a) := div_pos (mul_pos hx.1 hx.1) hd
    have hle : x*x≤a*a := by nlinarith [mul_pos (sub_pos.mpr hx.2) (add_pos hx.1 ha)]
    have hc : 0≤1-x*x/(a*a) := sub_nonneg.mpr ((div_le_one hd).mpr hle)
    have hbc : x*x/(a*a)+(1-x*x/(a*a))=1 := by ring
    have hada : a*a≤1 := by nlinarith [mul_pos ha (sub_pos.mpr ha1)]
    have hh := (K_concave k).2 (show a*a∈Icc (0:ℝ) 1 from ⟨hd.le,hada⟩)
      (show (0:ℝ)∈Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩) hb.le hc hbc
    change x*x/(a*a)*kfun k (a*a)+(1-x*x/(a*a))*kfun k 0 ≤
      kfun k (x*x/(a*a)*(a*a)+(1-x*x/(a*a))*0) at hh
    simp only [kzero,mul_zero,add_zero,div_mul_cancel₀ _ hd.ne',hroot] at hh
    exact (mul_pos hb (pow_pos ht _)).trans_le hh
  have hcont : Continuous (lowerFn k t) := by
    exact (continuous_const.mul (((K_continuous k).comp (continuous_id.mul continuous_id)).sqrt)).sub continuous_const
  apply concaveOn_of_hasDerivWithinAt2_nonpos (f' := lowerD k t)
    (f'' := fun x => 2*t*(K' k (x*x)*(-log (1-x*x)) -
      2*kfun k (x*x)/(1-x*x))/(sqrt (kfun k (x*x)))^3) (convex_Icc 0 a) hcont.continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    exact (lower_derivative hx.1 (hx.2.trans ha1) (hpos x hx)).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (lower_second_derivative hx.1 (hx.2.trans ha1) (hpos x hx)).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hp : x*x<1 := by nlinarith [mul_pos hx.1 (sub_pos.mpr (hx.2.trans ha1))]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (curvature_numerator (mul_pos hx.1 hx.1) hp (hpos x hx).le)) (by positivity)

end FranklV22ShiftMinorantConcavity
#print axioms FranklV22ShiftMinorantConcavity.lower_concave
