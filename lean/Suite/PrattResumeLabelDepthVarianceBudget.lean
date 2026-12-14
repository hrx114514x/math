import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
namespace Pratt
noncomputable section
set_option maxHeartbeats 1300000

theorem pratt_label_depth_complex_sq_expand (a b : ℂ) :
    ‖a-b‖^2=‖a‖^2+‖b‖^2-2*(a*star b).re := by
  change ‖a-b‖^2=‖a‖^2+‖b‖^2-2*(a*(starRingEnd ℂ) b).re
  simpa only [Complex.normSq_eq_norm_sq] using Complex.normSq_sub a b

theorem pratt_label_depth_variance_division_budget
    (a m A : ℂ) (v V c τ r s ε : ℝ) (ha : ‖a‖≤1)
    (hτ : (1/2:ℝ)≤τ) (hr : 0≤r) (hs : 0≤s) (he : 0≤ε)
    (hm : ‖m-A*a‖≤r*ε) (hv : |v-V*‖a‖^2|≤s*ε) :
    (v-2*c*(m*star a).re)/τ+c^2*‖a‖^2≤
      2*(|V-2*c*A.re+c^2|+c^2*|τ-1|)*‖a‖^2+2*(s+2*|c| *r)*ε := by
  let t := ‖a‖^2
  let d := V-2*c*A.re+c^2
  have hτ₀ : 0<τ := by linarith
  have ht : 0≤t := by unfold t; positivity
  have hMA : (A*a*star a).re=A.re*t := by
    have hA : a*star a=(t:ℂ) := by
      change a*(starRingEnd ℂ) a=_
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
    rw [mul_assoc,hA,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have hE : |(m*star a).re-A.re*t|≤r*ε := by
    rw [←hMA,←Complex.sub_re,←sub_mul]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,norm_star]
    exact (mul_le_mul hm ha (norm_nonneg _) (mul_nonneg hr he)).trans_eq (mul_one _)
  have hP : |(-2*c)*((m*star a).re-A.re*t)|≤(2*|c|)*(r*ε) := by
    rw [abs_mul,abs_mul,show |(-2:ℝ)|=2 by norm_num]
    exact mul_le_mul_of_nonneg_left hE (by positivity)
  have hQ : (-2*c)*((m*star a).re-A.re*t)≤(2*|c|)*(r*ε) :=
    (le_abs_self _).trans hP
  have hD : (d+c^2*(τ-1))*t≤(|d|+c^2*|τ-1|)*t :=
    mul_le_mul_of_nonneg_right
      (add_le_add (le_abs_self _) (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _))) ht
  have hX : v-2*c*(m*star a).re+τ*(c^2*t)≤
      (|d|+c^2*|τ-1|)*t+(s+2*|c| *r)*ε := by
    unfold d at hD
    linarith only [hD,hQ,(le_abs_self (v-V*t)).trans hv]
  have hUp : 0≤(|d|+c^2*|τ-1|)*t+(s+2*|c| *r)*ε := by positivity
  have hStep := (div_le_div_of_nonneg_right hX hτ₀.le).trans
    (div_le_div_of_nonneg_left hUp (by norm_num : (0:ℝ)<1/2) hτ)
  rw [add_div,show τ*(c^2*t)/τ=c^2*t by field_simp [hτ₀.ne'] <;> ring] at hStep
  change (v-2*c*(m*star a).re)/τ+c^2*t≤_
  exact hStep.trans_eq (by norm_num [d,t] <;> ring)

#print axioms pratt_label_depth_complex_sq_expand
#print axioms pratt_label_depth_variance_division_budget
end
end Pratt
