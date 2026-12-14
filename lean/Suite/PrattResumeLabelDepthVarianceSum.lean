import Suite.PrattResumeLabelDepthVarianceBudget
import Suite.PrattResumeLabelDepthPrimitive
namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1800000

theorem pratt_label_depth_variance_finite_sum (P : Finset ℕ)
    (F : ℕ→ℂ) (a : ℂ) (c u : ℝ) (hu : 0<u) :
    (∑ p∈P,‖F p/(u:ℂ)-(c:ℂ)*a‖^2)=
      (∑ p∈P,‖F p‖^2)/u^2+(P.card:ℝ)*c^2*‖a‖^2-
      2*c*((∑ p∈P,F p)*star a).re/u := by
  have hc : star (c:ℂ)=(c:ℂ) := by rw [Complex.star_def,Complex.conj_ofReal]
  have hPt (p : ℕ) :
      ‖F p/(u:ℂ)-(c:ℂ)*a‖^2=‖F p‖^2/u^2+c^2*‖a‖^2-
        (2*c)*(F p*star a).re/u := by
    rw [pratt_label_depth_complex_sq_expand,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,div_pow,mul_pow,sq_abs,star_mul,hc]
    have hId : F p/(u:ℂ)*(star a*(c:ℂ))=((c/u:ℝ):ℂ)*(F p*star a) := by
      push_cast
      ring
    rw [hId,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring
  simp_rw [hPt]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_div,Finset.sum_const,nsmul_eq_mul,
    ←Finset.sum_div,←Finset.mul_sum]
  have hSum : (∑ p∈P,(F p*star a).re)=((∑ p∈P,F p*star a)).re := by
    exact (map_sum Complex.reCLM (fun p=>F p*star a) P).symm
  rw [hSum,←Finset.sum_mul]
  ring

theorem pratt_label_depth_variance_from_uncorrected (F : ℕ→ℂ) (a : ℂ) (c u τ : ℝ)
    (hu : 0<u) (hτ : 0<τ)
    (hNorm : τ=u*Real.exp (-u)*((prattLabelExpPrimeCut u).card:ℝ)) :
    ((∑ p∈prattLabelExpPrimeCut u,‖F p/(u:ℂ)-(c:ℂ)*a‖^2)/
      ((prattLabelExpPrimeCut u).card:ℝ))=
    ((prattLabelDepthMean (fun p=>F p*star (F p)) u).re/u-
      2*c*(prattLabelDepthMean F u*star a).re)/τ+c^2*‖a‖^2 := by
  let P := prattLabelExpPrimeCut u
  have hN : (P.card:ℝ)≠0 := by
    intro hh
    change τ=u*Real.exp (-u)*(P.card:ℝ) at hNorm
    rw [hh,mul_zero] at hNorm
    exact hτ.ne' hNorm
  have hId (p : ℕ) : (F p*star (F p)).re=‖F p‖^2 := by
    change (F p*(starRingEnd ℂ) (F p)).re=_
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rw [pratt_label_depth_variance_finite_sum _ _ _ _ _ hu,hNorm]
  have hSq : (prattLabelDepthMean (fun p=>F p*star (F p)) u).re=
      Real.exp (-u)*(∑ p∈P,‖F p‖^2) := by
    unfold prattLabelDepthMean
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    change Real.exp (-u)*Complex.reCLM (∑ p∈P,F p*star (F p))=_
    rw [map_sum]
    simp only [Complex.reCLM_apply,hId]
  have hCross : (prattLabelDepthMean F u*star a).re=
      Real.exp (-u)*((∑ p∈P,F p)*star a).re := by
    unfold prattLabelDepthMean
    rw [mul_assoc,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [hSq,hCross]
  change ((∑ p∈P,‖F p‖^2)/u^2+(P.card:ℝ)*c^2*‖a‖^2-2*c*((∑ p∈P,F p)*star a).re/u)/(P.card:ℝ)=_
  field_simp [hu.ne',hN,(Real.exp_pos (-u)).ne']
  ring

#print axioms pratt_label_depth_variance_finite_sum
#print axioms pratt_label_depth_variance_from_uncorrected
end
end Pratt
