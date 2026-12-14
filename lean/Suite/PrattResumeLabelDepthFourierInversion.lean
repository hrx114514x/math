import Suite.PrattResumeLabelDepthFourier
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
namespace Pratt
open MeasureTheory
open scoped BigOperators Classical Interval
noncomputable section
set_option maxHeartbeats 1900000

theorem pratt_label_integer_phase_integral (n : ℤ) :
    (∫ θ in (0:ℝ)..2*Real.pi,Complex.exp ((n:ℂ)*(θ:ℂ)*Complex.I))=
      if n=0 then (2*Real.pi:ℝ) else 0 := by
  by_cases hn : n=0
  · subst n
    simp [intervalIntegral.integral_const,smul_eq_mul]
  · rw [if_neg hn]
    let c : ℂ := (n:ℂ)*Complex.I
    have hc : c≠0 := mul_ne_zero (by exact_mod_cast hn) Complex.I_ne_zero
    have hf (t : ℝ) : HasDerivAt (fun x : ℝ=>Complex.exp (c*(x:ℂ))/c)
        (Complex.exp ((n:ℂ)*(t:ℂ)*Complex.I)) t := by
      have h := (((hasDerivAt_id t).ofReal_comp.const_mul c).cexp).div_const c
      convert h using 1
      · unfold c
        rw [show (n:ℂ)*(t:ℂ)*Complex.I=(n:ℂ)*Complex.I*(t:ℂ) by ring]
        simpa only [id_eq,Complex.ofReal_one,mul_one] using ((mul_div_cancel_right₀ (Complex.exp (c*(t:ℂ))) hc)).symm
    have hCont : Continuous (fun t : ℝ=>Complex.exp ((n:ℂ)*(t:ℂ)*Complex.I)) :=
      Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hf t) (hCont.intervalIntegrable _ _)]
    have he : Complex.exp (c*((2*Real.pi:ℝ):ℂ))=1 := by
      unfold c
      push_cast
      rw [show (n:ℂ)*Complex.I*(2*(Real.pi:ℂ))=(n:ℂ)*(2*(Real.pi:ℂ)*Complex.I) by ring,
        Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]
    rw [he,Complex.ofReal_zero,mul_zero,Complex.exp_zero,sub_self]

theorem pratt_label_depth_fourier_inversion (g : ℕ→ℝ) (p j : ℕ) :
    (∫ θ in (0:ℝ)..2*Real.pi,
      Complex.exp (-(j:ℂ)*(θ:ℂ)*Complex.I)*
        prattLabelDepthGenerating (Complex.exp ((θ:ℂ)*Complex.I)) g p)=
      ((2*Real.pi:ℝ):ℂ)*
        ∑ w∈(prattDownWords p).filter (fun w=>w.length=j),(g (w.getLastD p):ℂ) := by
  let W := prattDownWords p
  let F (w : List ℕ) (θ : ℝ) := Complex.exp ((((w.length:ℤ)-(j:ℤ):ℤ):ℂ)*(θ:ℂ)*Complex.I)*
    (g (w.getLastD p):ℂ)
  have hE (θ : ℝ) : Complex.exp (-(j:ℂ)*(θ:ℂ)*Complex.I)*
        prattLabelDepthGenerating (Complex.exp ((θ:ℂ)*Complex.I)) g p=∑ w∈W,F w θ := by
    unfold prattLabelDepthGenerating
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w hw
    unfold F
    rw [←Complex.exp_nat_mul,←mul_assoc,←Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hE]
  rw [intervalIntegral.integral_finset_sum]
  · rw [Finset.mul_sum,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w hw
    rw [intervalIntegral.integral_mul_const,pratt_label_integer_phase_integral]
    by_cases H : w.length=j
    · have hn : (w.length:ℤ)-(j:ℤ)=0 := by omega
      simp [H,hn]
    · have hn : (w.length:ℤ)-(j:ℤ)≠0 := by omega
      simp [H,hn]
  · intro w hw
    have hc : Continuous (F w) := by
      unfold F
      exact (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).mul continuous_const
    exact hc.intervalIntegrable _ _

#print axioms pratt_label_integer_phase_integral
#print axioms pratt_label_depth_fourier_inversion
end
end Pratt
