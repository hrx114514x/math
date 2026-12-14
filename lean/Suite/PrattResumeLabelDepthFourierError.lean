import Suite.PrattResumeLabelDepthFourierInversion
import Suite.PrattResumeLabelDepthPoissonInversion
import Suite.PrattResumeLabelDepthCoefficientContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology Interval
noncomputable section
set_option maxHeartbeats 1900000

def prattLabelDepthCircle (t : ℝ) : ℂ := Complex.exp ((t:ℂ)*Complex.I)
def prattLabelDepthFourierError (T C : ℝ) (g : ℕ→ℝ) (p : ℕ) (t : ℝ) : ℂ :=
  prattLabelDepthGenerating (prattLabelDepthCircle t) g p/(Real.log (p:ℝ):ℂ)-
    (C:ℂ)*Complex.exp ((T:ℂ)*(prattLabelDepthCircle t-1))

theorem pratt_label_depth_circle_periodic :
    Function.Periodic prattLabelDepthCircle (2*Real.pi) := by
  intro t
  unfold prattLabelDepthCircle
  push_cast
  rw [add_mul,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]

theorem pratt_label_depth_circle_norm (t : ℝ) : ‖prattLabelDepthCircle t‖=1 := by
  unfold prattLabelDepthCircle
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

theorem pratt_label_depth_fourier_error_bound (T C : ℝ) (hT : 0≤T)
    (g : ℕ→ℝ) (p j : ℕ) :
    |(∑ w∈(prattDownWords p).filter (fun w=>w.length=j),g (w.getLastD p))/
      Real.log (p:ℝ)-C*prattLabelPoisson T j|≤
      (∫ t in -Real.pi..Real.pi,‖prattLabelDepthFourierError T C g p t‖)/(2*Real.pi) := by
  let B := 2*Real.pi
  let e (t : ℝ) := Complex.exp (-(j:ℂ)*(t:ℂ)*Complex.I)
  let a (t : ℝ) := prattLabelDepthGenerating (prattLabelDepthCircle t) g p
  let h (t : ℝ) := Complex.exp ((T:ℂ)*(prattLabelDepthCircle t-1))
  let E := prattLabelDepthFourierError T C g p
  let D := ∑ w∈(prattDownWords p).filter (fun w=>w.length=j),g (w.getLastD p)
  let b := D/Real.log (p:ℝ)-C*prattLabelPoisson T j
  have hB : 0<B := by unfold B; positivity
  have hC : Continuous prattLabelDepthCircle := by
    unfold prattLabelDepthCircle
    exact Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have he : Continuous e := Complex.continuous_exp.comp
    ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  have ha : Continuous a := (pratt_label_depth_poly_continuous g p).comp hC
  have hh : Continuous h := Complex.continuous_exp.comp (continuous_const.mul (hC.sub continuous_const))
  have hE : Continuous E := (ha.div_const _).sub (continuous_const.mul hh)
  have hI (f : ℝ→ℂ) (hf : Continuous f) : IntervalIntegrable f volume 0 B :=
    hf.intervalIntegrable _ _
  have hInvA : (∫ t in (0:ℝ)..B,e t*a t)=(B:ℂ)*(D:ℂ) := by
    simpa only [B,e,a,D,prattLabelDepthCircle,Complex.ofReal_sum] using pratt_label_depth_fourier_inversion g p j
  have hInvH : (∫ t in (0:ℝ)..B,e t*h t)=(B:ℂ)*(prattLabelPoisson T j:ℂ) :=
    pratt_label_depth_poisson_fourier_inversion T hT j
  have hQ : (∫ t in (0:ℝ)..B,e t*E t)=(B:ℂ)*(b:ℂ) := by
    have hEq : (∫ t in (0:ℝ)..B,e t*E t)=
        (∫ t in (0:ℝ)..B,(e t*a t)/(Real.log (p:ℝ):ℂ)-(C:ℂ)*(e t*h t)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      unfold E prattLabelDepthFourierError a h
      ring
    rw [hEq,intervalIntegral.integral_sub ((he.mul ha).div_const _ |>.intervalIntegrable _ _)
      ((continuous_const.mul (he.mul hh)).intervalIntegrable _ _),
      intervalIntegral.integral_div,intervalIntegral.integral_const_mul,hInvA,hInvH]
    unfold b
    push_cast
    ring
  have hNe (t : ℝ) : ‖e t‖=1 := by
    unfold e
    rw [Complex.norm_exp]
    simp [Complex.mul_re,Complex.mul_im]
  have hPer : Function.Periodic (fun t=>‖E t‖) B := by
    intro t
    have hP := pratt_label_depth_circle_periodic t
    unfold E prattLabelDepthFourierError
    exact congrArg (fun z=>‖prattLabelDepthGenerating z g p/(Real.log (p:ℝ):ℂ)-
      (C:ℂ)*Complex.exp ((T:ℂ)*(z-1))‖) hP
  have hShift : (∫ t in (0:ℝ)..B,‖E t‖)=(∫ t in -Real.pi..Real.pi,‖E t‖) := by
    simpa only [zero_add,B,show -Real.pi+2*Real.pi=Real.pi by ring] using
      hPer.intervalIntegral_add_eq (0:ℝ) (-Real.pi)
  have hUp := intervalIntegral.norm_integral_le_integral_norm (μ:=volume) (f:=fun t=>e t*E t) hB.le
  simp only [norm_mul,hNe,one_mul] at hUp
  rw [hShift,hQ,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hB] at hUp
  exact (le_div_iff₀ hB).mpr (by simpa only [mul_comm] using hUp)

#print axioms pratt_label_depth_fourier_error_bound
end
end Pratt
