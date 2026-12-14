import Suite.PrattResumeLabelDepthVarianceCoefficient
import Suite.PrattResumeLabelDepthVarianceFactor
import Suite.PrattResumeLabelDepthVarianceSum
import Suite.PrattResumeLabelDepthConditionalPNT
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 2100000

def prattLabelDepthPrimeNormalizer (u : ℝ) : ℝ :=
  u*Real.exp (-u)*((prattLabelExpPrimeCut u).card:ℝ)

def prattLabelDepthCenteredCut (g : ℕ→ℝ) (c u : ℝ) (z : ℂ) : ℝ :=
  (∑ p∈prattLabelExpPrimeCut u,
    ‖prattLabelDepthGenerating z g p/(u:ℂ)-(c:ℂ)*prattLabelDepthFactor (z-1) u‖^2)/
       ((prattLabelExpPrimeCut u).card:ℝ)

theorem pratt_labels_depth_near_variance (H : PrattLabelsExternalH) (c : ℝ) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ u : ℝ in atTop,
      ∀ z : ℂ, ‖z‖≤1→7/8≤z.re→∀ g : ℕ→ℝ,(∀ q,q.Prime→|g q|≤1) →
      prattLabelDepthCenteredCut g c u z≤
        2*(|prattLabelVarianceLeading z g c|+c^2*|prattLabelDepthPrimeNormalizer u-1|)*
          (Real.exp (-(Real.log u)*(1-z.re)))^2+K*u^(-(2/5:ℝ)) := by
  obtain ⟨K,hK,HK⟩:=pratt_labels_depth_near_second_moment H
  obtain ⟨J,hJ,HJ⟩:=pratt_labels_depth_generating_mean_near_arc H (2/5) (by norm_num) (by norm_num)
  have hNorm : Tendsto prattLabelDepthPrimeNormalizer atTop (𝓝 1) :=
    pratt_labels_conditional_prime_normalization H
  refine ⟨2*(K+2*|c| * J),by positivity,?_⟩
  filter_upwards [HK,eventually_ge_atTop (4:ℝ),hNorm.eventually (eventually_ge_nhds (by norm_num : (1/2:ℝ)<1))]
    with u HK hu hτ
  intro z hz hZ g hg
  let F := prattLabelDepthGenerating z g
  let S := prattLabelDepthMean (fun p=>F p*star (F p)) u
  let R := prattLabelDepthMean F u
  let A := z*prattLabelDepthLeadingCoefficient z F
  let V := prattLabelDepthNearSecondCoeff z z g g
  let a := prattLabelDepthFactor (z-1) u
  let τ := prattLabelDepthPrimeNormalizer u
  have hu₀ : 0<u := by linarith
  have hτ' : 0<τ := by linarith
  have ha : ‖a‖≤1 := by
    have h₀ := (le_abs_self z.re).trans ((Complex.abs_re_le_norm _).trans hz)
    unfold a
    rw [pratt_label_depth_variance_factor_phase z u hu₀]
    exact (Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
      (Real.log_nonneg (by linarith : 1≤u))) (by linarith : 0≤1-z.re))).trans_eq Real.exp_zero
  have hFirst : ‖R-A*a‖≤J*u^(-(2/5:ℝ)) := (HJ u hu z hz hZ g hg).2
  have hSecond : |S.re/u-V.re*‖a‖^2|≤K*u^(-(2/5:ℝ)) := by
    have H₀ : ‖S-V*(u:ℂ)^(z+star z-1)‖≤K*u^(3/5:ℝ) := HK z z hz hz hZ hZ g g hg hg
    have H₁ : ‖(S-V*(u:ℂ)^(z+star z-1))/(u:ℂ)‖≤K*u^(3/5:ℝ)/u := by
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu₀]
      exact div_le_div_of_nonneg_right H₀ hu₀.le
    rw [sub_div,mul_div_assoc,pratt_label_depth_variance_factor z u hu₀] at H₁
    have H₂ := (Complex.abs_re_le_norm (S/(u:ℂ)-V*((‖a‖^2:ℝ):ℂ))).trans H₁
    rw [Complex.sub_re,Complex.div_ofReal_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at H₂
    refine H₂.trans_eq ?_
    rw [mul_div_assoc,show u^(3/5:ℝ)/u=u^(-(2/5:ℝ)) by
      rw [show (-(2/5):ℝ)=3/5-1 by norm_num,Real.rpow_sub hu₀,Real.rpow_one]]
  have h := pratt_label_depth_variance_division_budget a R A (S.re/u) V.re c τ
    J K (u^(-(2/5:ℝ))) ha hτ hJ.le hK.le (Real.rpow_nonneg hu₀.le _) hFirst hSecond
  unfold prattLabelDepthCenteredCut
  rw [pratt_label_depth_variance_from_uncorrected F a c u τ hu₀ hτ' rfl]
  change (S.re/u-2*c*(R*star a).re)/τ+c^2*‖a‖^2≤_
  rw [prattLabelVarianceLeading,←pratt_label_depth_variance_factor_phase z u hu₀]
  exact h

#print axioms pratt_labels_depth_near_variance
end
end Pratt
