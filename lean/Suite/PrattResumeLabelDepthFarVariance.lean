import Suite.PrattResumeLabelDepthNearVariance
import Suite.PrattResumeLabelDepthFarSecondMoment
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology Interval
noncomputable section
set_option maxHeartbeats 1800000

theorem pratt_labels_depth_far_variance (H : PrattLabelsExternalH) (c : ℝ) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ u : ℝ in atTop,
      ∀ z : ℂ, ‖z‖≤1→z.re≤7/8→∀ g : ℕ→ℝ,(∀ q,q.Prime→|g q|≤1) →
      prattLabelDepthCenteredCut g c u z≤K*u^(-(1/8:ℝ)) := by
  obtain ⟨K,hK,HK⟩:=pratt_labels_depth_far_second_moment H
  have hNorm : Tendsto prattLabelDepthPrimeNormalizer atTop (𝓝 1) :=
    pratt_labels_conditional_prime_normalization H
  refine ⟨4*K+2*c^2,by positivity,?_⟩
  filter_upwards [HK,eventually_ge_atTop (1:ℝ),hNorm.eventually (eventually_ge_nhds (by norm_num : (1/2:ℝ)<1))]
    with u HK hu hτ
  intro z hz hZ g hg
  let F := prattLabelDepthGenerating z g
  let S := prattLabelDepthMean (fun p=>F p*star (F p)) u
  let a := prattLabelDepthFactor (z-1) u
  let τ := prattLabelDepthPrimeNormalizer u
  let P := prattLabelExpPrimeCut u
  have hu₀ : 0<u := by linarith
  have hτ' : 0<τ := by linarith
  have hN : 0<(P.card:ℝ) := by
    by_contra! H₀
    have hh : (P.card:ℝ)=0 := le_antisymm H₀ (Nat.cast_nonneg _)
    change 0<u*Real.exp (-u)*(P.card:ℝ) at hτ'
    rw [hh,mul_zero] at hτ'
    exact (lt_irrefl _ hτ')
  have hS : S.re≤K*u^(7/8:ℝ) :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (HK z z hz hz hZ g g hg hg))
  have hAvg : (∑ p∈P,‖F p/(u:ℂ)‖^2)/((P.card:ℝ))≤2*K*u^(-(1/8:ℝ)) := by
    have H₁ := pratt_label_depth_variance_from_uncorrected F a 0 u τ hu₀ hτ' rfl
    simp only [Complex.ofReal_zero,zero_mul,mul_zero,sub_zero,zero_pow (by norm_num : (2:ℕ)≠0),add_zero] at H₁
    change (∑ p∈P,‖F p/(u:ℂ)‖^2)/((P.card:ℝ))=(S.re/u)/τ at H₁
    rw [H₁]
    refine ((div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hS hu₀.le) hτ'.le).trans
      (div_le_div_of_nonneg_left (div_nonneg (by positivity) hu₀.le) (by norm_num) hτ)).trans_eq ?_
    rw [mul_div_assoc,show u^(7/8:ℝ)/u=u^(-(1/8:ℝ)) by
      rw [show (-(1/8):ℝ)=7/8-1 by norm_num,Real.rpow_sub hu₀,Real.rpow_one]
    ]
    norm_num
    <;> ring
  have hBase : ‖(c:ℂ)*a‖^2≤c^2*u^(-(1/8:ℝ)) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    unfold a
    rw [pratt_label_depth_factor_norm _ u hu₀,←Real.rpow_mul_natCast hu₀.le,Complex.sub_re,Complex.one_re]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hu (by push_cast; linarith)) (sq_nonneg _)
  have hPt (p : ℕ) : ‖F p/(u:ℂ)-(c:ℂ)*a‖^2≤2*‖F p/(u:ℂ)‖^2+2*‖(c:ℂ)*a‖^2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) _).trans ?_
    nlinarith [sq_nonneg (‖F p/(u:ℂ)‖-‖(c:ℂ)*a‖)]
  have hSum := Finset.sum_le_sum (fun p (_ : p∈P)=>hPt p)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at hSum
  unfold prattLabelDepthCenteredCut
  change (∑ p∈P,‖F p/(u:ℂ)-(c:ℂ)*a‖^2)/((P.card:ℝ))≤_
  refine (div_le_div_of_nonneg_right hSum hN.le).trans ?_
  rw [add_div,mul_div_assoc 2,show (P.card:ℝ)*(2*‖(c:ℂ)*a‖^2)/(P.card:ℝ)=
    2*‖(c:ℂ)*a‖^2 by field_simp [hN.ne'] <;> ring]
  exact (add_le_add (mul_le_mul_of_nonneg_left hAvg (by norm_num))
    (mul_le_mul_of_nonneg_left hBase (by norm_num))).trans_eq (by ring)

#print axioms pratt_labels_depth_far_variance
end
end Pratt
