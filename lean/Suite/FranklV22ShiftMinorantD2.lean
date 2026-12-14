import Suite.FranklV22ShiftMinorantCurvature
import Mathlib.Analysis.SpecialFunctions.Sqrt
namespace FranklV22ShiftMinorantD2
open Real Set FranklV22ShiftKernelJensen FranklV22ShiftKernelTail FranklV22ShiftMinorantCurvature

theorem slope_derivative {k z : ℝ} (hz : 0<z) (hz1 : z<1) :
    HasDerivAt (K' k) (-1/(z*(1-z))) z := by
  have h₁ : HasDerivAt (fun x : ℝ => 1-x) (-1) z := by
    simpa using (hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_id z)
  have h₂ := (hasDerivAt_log (sub_pos.mpr hz1).ne').comp (h := fun x : ℝ => 1-x) z h₁
  have h₃ := hasDerivAt_log hz.ne'
  have hh := ((h₂.sub h₃).sub (hasDerivAt_const z k))
  convert hh using 1
  simp only [Function.comp_apply, mul_neg, mul_one,sub_zero]
  field_simp [hz.ne',ne_of_gt (sub_pos.mpr hz1)]
  ring

noncomputable def lowerFn (k t x : ℝ) := 2*t*sqrt (kfun k (x*x))-t^2
noncomputable def lowerD (k t x : ℝ) := (2*t*x*K' k (x*x))/sqrt (kfun k (x*x))

theorem lower_derivative {k t x : ℝ} (hx : 0<x) (hx1 : x<1) (hK : 0<kfun k (x*x)) :
    HasDerivAt (lowerFn k t) (lowerD k t x) x := by
  have hx2 : x*x<1 := by nlinarith [mul_pos hx (sub_pos.mpr hx1)]
  have hsq : HasDerivAt (fun y : ℝ => y*y) (2*x) x := by
    convert (hasDerivAt_id x).mul (hasDerivAt_id x) using 1
    simp only [id_eq,one_mul,mul_one]
    ring
  have hk := (K_derive (k:=k) (mul_pos hx hx) hx2).comp (h := fun y : ℝ => y*y) x hsq
  have hs := (hk.sqrt hK.ne').const_mul (2*t)
  convert hs.sub (hasDerivAt_const x (t^2)) using 1
  unfold lowerD
  simp only [Function.comp_apply, sub_zero]
  field_simp [(sqrt_pos_of_pos hK).ne']
  ring

theorem lower_second_derivative {k t x : ℝ} (hx : 0<x) (hx1 : x<1) (hK : 0<kfun k (x*x)) :
    HasDerivAt (lowerD k t) (2*t*(K' k (x*x)*(-log (1-x*x)) -
      2*kfun k (x*x)/(1-x*x))/(sqrt (kfun k (x*x)))^3) x := by
  have hx2 : x*x<1 := by nlinarith [mul_pos hx (sub_pos.mpr hx1)]
  have hsq : HasDerivAt (fun y : ℝ => y*y) (2*x) x := by
    convert (hasDerivAt_id x).mul (hasDerivAt_id x) using 1
    simp only [id_eq,one_mul,mul_one]
    ring
  have hk := (K_derive (k:=k) (mul_pos hx hx) hx2).comp (h := fun y : ℝ => y*y) x hsq
  have hS := hk.sqrt hK.ne'
  have hD := (slope_derivative (k:=k) (mul_pos hx hx) hx2).comp (h := fun y : ℝ => y*y) x hsq
  have hN := ((hasDerivAt_id x).const_mul (2*t)).mul hD
  have hp := sqrt_pos_of_pos hK
  have hQ := hN.div hS hp.ne'
  convert hQ using 1
  simp only [Function.comp_apply,id_eq,mul_one]
  rw [← tangent_intercept k (x*x)]
  have he := sq_sqrt hK.le
  field_simp [hp.ne',hx.ne',ne_of_gt (sub_pos.mpr hx2)]
  generalize sqrt (kfun k (x*x)) = s at he ⊢
  rw [←he]
  ring

end FranklV22ShiftMinorantD2
#print axioms FranklV22ShiftMinorantD2.lower_second_derivative
