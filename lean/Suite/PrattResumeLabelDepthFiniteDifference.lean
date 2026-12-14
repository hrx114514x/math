import Suite.PrattResumeLabelDepthDifferenceGlobal
import Suite.PrattResumeLabelDepthHeightMoments
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1200000

def prattLabelDepthCenteredPhaseQuotient (T h : ℝ) (p : ℕ) : ℂ :=
  (prattLabelCenteredDepthGenGlobal T h p-(vertices p:ℂ))/
    ((h:ℂ)*Complex.I*(Real.log (p:ℝ):ℂ))

theorem pratt_label_depth_phase_quotient_error (T h : ℝ) (hT : 0≤T) (hh : h≠0)
    (p : ℕ) (hp : p.Prime) :
    ‖prattLabelDepthCenteredPhaseQuotient T h p-
      ((prattLabelTotalDepth p:ℂ)-(T:ℂ)*(vertices p:ℂ))/(Real.log (p:ℝ):ℂ)‖≤
      (6/Real.log 2)*|h| *((height p:ℝ)+T)^2 := by
  have hL : 0<Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hI : ((h:ℂ)*Complex.I)≠0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hh) Complex.I_ne_zero
  have hW (w : List ℕ) (hw : w∈prattDownWords p) : ((w.length:ℝ)-T)^2≤((height p:ℝ)+T)^2 := by
    have H : (w.length:ℝ)≤height p := by
      exact_mod_cast pratt_label_word_length_le_height hp w hw
    have hW' : |(w.length:ℝ)-T|≤(height p:ℝ)+T := by
      exact abs_le.mpr ⟨by linarith [show 0≤(w.length:ℝ) by positivity,
        show 0≤(height p:ℝ) by positivity],by linarith⟩
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hW' 2
  have hS : (∑ w∈prattDownWords p,((w.length:ℝ)-T)^2)≤(vertices p:ℝ)*((height p:ℝ)+T)^2 :=
    (Finset.sum_le_sum hW).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul,pratt_down_words_card])
  have hv := pratt_label_vertices_log_upper p hp
  unfold prattLabelDepthCenteredPhaseQuotient
  rw [show (prattLabelCenteredDepthGenGlobal T h p-(vertices p:ℂ))/
          ((h:ℂ)*Complex.I*(Real.log (p:ℝ):ℂ))-
        ((prattLabelTotalDepth p:ℂ)-(T:ℂ)*(vertices p:ℂ))/(Real.log (p:ℝ):ℂ)=
        (prattLabelCenteredDepthGenGlobal T h p-(vertices p:ℂ)-
          (h:ℂ)*Complex.I*((prattLabelTotalDepth p:ℂ)-(T:ℂ)*(vertices p:ℂ)))/
          ((h:ℂ)*Complex.I*(Real.log (p:ℝ):ℂ)) by
      have he := mul_div_mul_left ((prattLabelTotalDepth p:ℂ)-(T:ℂ)*(vertices p:ℂ))
        (Real.log (p:ℝ):ℂ) hI
      rw [←he,←sub_div]]
  rw [norm_div,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hL]
  have hh₀ : 0 < |h| := abs_pos.mpr hh
  refine (div_le_iff₀ (mul_pos hh₀ hL)).mpr ?_
  have H := (pratt_label_centered_depth_first_difference_global T h p).trans
    (mul_le_mul_of_nonneg_left hS (by positivity))
  refine H.trans ?_
  have hHv := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv (sq_nonneg ((height p:ℝ)+T)))
    (show 0≤3*h^2 by positivity)
  refine hHv.trans_eq ?_
  rw [←sq_abs h]
  ring

#print axioms pratt_label_depth_phase_quotient_error
end
end Pratt
