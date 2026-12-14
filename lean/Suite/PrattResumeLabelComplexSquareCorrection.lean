import Suite.PrattResumeLabelDepthPrimitive
import Mathlib.Analysis.PSeries
namespace Pratt
open MeasureTheory Set
open scoped BigOperators Classical Interval
noncomputable section
set_option maxHeartbeats 2100000

def prattLabelComplexModelCorrection (Y : ℕ→ℂ) (u : ℝ) : ℂ :=
  ∑ q∈prattLabelExpPrimeCut u,Y q/((q:ℂ)*(((q:ℝ):ℂ)-1))

theorem pratt_label_depth_model_primitive_exact (Y : ℕ→ℂ) (u : ℝ) (hu : 0≤u) :
    prattLabelDepthModel Y u=
      prattLabelDepthMean Y u+prattLabelDepthPrimitive Y u+prattLabelComplexModelCorrection Y u := by
  apply Complex.ext
  · simpa only [prattLabelDepthModel,prattLabelDepthMean,prattLabelDepthPrimitive,
      prattLabelComplexModelCorrection,prattLabelExpPrimeCut,prattLabelPrimeChildModel,
      prattLabelRenewalCorrection,prattLabelRenewalProfile,prattLabelExpPrimeSum,
      Complex.add_re,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,pratt_label_divisor_coordinate_re,←Complex.ofReal_natCast,
      ←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_mul,Complex.div_ofReal_re]
        using pratt_label_renewal_partial_source (fun q=>(Y q).re) u hu
  · simpa only [prattLabelDepthModel,prattLabelDepthMean,prattLabelDepthPrimitive,
      prattLabelComplexModelCorrection,prattLabelExpPrimeCut,prattLabelPrimeChildModel,
      prattLabelRenewalCorrection,prattLabelRenewalProfile,prattLabelExpPrimeSum,
      Complex.add_im,Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero,pratt_label_divisor_coordinate_im,←Complex.ofReal_natCast,
      ←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_mul,Complex.div_ofReal_im]
        using pratt_label_renewal_partial_source (fun q=>(Y q).im) u hu

theorem pratt_label_log_square_correction (B : ℝ) (hB : 0<B) :
    ∃ K : ℝ,0<K ∧ ∀ Y : ℕ→ℂ,(∀ q,q.Prime→‖Y q‖≤B*(Real.log (q:ℝ))^2) →
      ∀ u : ℝ,‖prattLabelComplexModelCorrection Y u‖≤K := by
  let w (q : ℕ) := 1/(q:ℝ)^(3/2:ℝ)
  have hS : Summable w := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have h₀ (q : ℕ) : 0≤w q := by unfold w; positivity
  refine ⟨32*B*(∑' q,w q)+1,add_pos_of_nonneg_of_pos
    (mul_nonneg (by positivity) (tsum_nonneg h₀)) (by norm_num),?_⟩
  intro Y hY u
  let P := prattLabelExpPrimeCut u
  unfold prattLabelComplexModelCorrection
  refine (norm_sum_le _ _).trans ?_
  have hPt (q : ℕ) (hq : q∈P) :
      ‖Y q/((q:ℂ)*(((q:ℝ):ℂ)-1))‖≤(32*B)*w q := by
    have hqp := (Finset.mem_filter.mp hq).2
    have hq₂ : (2:ℝ)≤q := by exact_mod_cast hqp.two_le
    have hq₀ : 0<(q:ℝ) := by linarith
    have hqL : 0≤Real.log (q:ℝ) := Real.log_nonneg (by linarith)
    have hNeg : ‖((q:ℝ):ℂ)-1‖=(q:ℝ)-1 := by
      rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]
    have hPow : Real.log (q:ℝ)≤4*(q:ℝ)^(1/4:ℝ) := by
      have H := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hq₀ (1/4:ℝ))
      rw [Real.log_rpow hq₀] at H
      linarith
    have hSq : (Real.log (q:ℝ))^2≤16*(q:ℝ)^(1/2:ℝ) := by
      refine (pow_le_pow_left₀ hqL hPow 2).trans_eq ?_
      rw [mul_pow,show ((q:ℝ)^(1/4:ℝ))^2=((q:ℝ)^(1/4:ℝ))^(2:ℝ) from
        (Real.rpow_natCast _ 2).symm,←Real.rpow_mul hq₀.le]
      norm_num
    rw [norm_div,norm_mul,Complex.norm_natCast,hNeg]
    refine (div_le_div_of_nonneg_right ((hY q hqp).trans (mul_le_mul_of_nonneg_left hSq hB.le)) (mul_nonneg hq₀.le (by linarith))).trans ?_
    unfold w
    rw [mul_one_div]
    have hR : (q:ℝ)^(3/2:ℝ)=(q:ℝ)*(q:ℝ)^(1/2:ℝ) := by
      rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hq₀,Real.rpow_one]
    rw [hR]
    apply (div_le_div_iff₀ (mul_pos hq₀ (by linarith : 0<(q:ℝ)-1)) (by positivity)).mpr
    have hs : (q:ℝ)^(1/2:ℝ)*(q:ℝ)^(1/2:ℝ)=(q:ℝ) := by
      rw [←Real.rpow_add hq₀,show (1/2:ℝ)+1/2=1 by norm_num,Real.rpow_one]
    calc
      _ = 16*B*(q:ℝ)^2 := by
        calc
          _ = (16*B*(q:ℝ))*((q:ℝ)^(1/2:ℝ)*(q:ℝ)^(1/2:ℝ)) := by ring
          _ = _ := by rw [hs]; ring
      _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg hB.le hq₀.le) (show 0≤(q:ℝ)-2 by linarith)]
  change (∑ q∈P,‖Y q/((q:ℂ)*(((q:ℝ):ℂ)-1))‖)≤_
  refine (Finset.sum_le_sum hPt).trans ?_
  rw [←Finset.mul_sum]
  exact ((mul_le_mul_of_nonneg_left (hS.sum_le_tsum P (fun q _=>h₀ q)) (by positivity))).trans
    (le_add_of_nonneg_right (by norm_num))

#print axioms pratt_label_depth_model_primitive_exact
#print axioms pratt_label_log_square_correction
end
end Pratt
