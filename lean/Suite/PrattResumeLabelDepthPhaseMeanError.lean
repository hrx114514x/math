import Suite.PrattResumeLabelDepthFourierError
import Suite.PrattResumeLabelDepthNearVariance
import Suite.PrattResumeLabelDepthPrimeNormReplace
import Suite.PrattResumeLabelCoordinateMean
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology Interval
noncomputable section
set_option maxHeartbeats 1700000

def prattLabelDepthMeanFourierError (g : ℕ→ℝ) (c T t : ℝ) : ℝ :=
  (∑ p∈prattLabelExpPrimeCut (Real.exp T),‖prattLabelDepthFourierError T c g p t‖)/
     ((prattLabelExpPrimeCut (Real.exp T)).card:ℝ)

theorem pratt_label_depth_mean_fourier_continuous (g : ℕ→ℝ) (c T : ℝ) :
    Continuous (prattLabelDepthMeanFourierError g c T) := by
  have hC : Continuous prattLabelDepthCircle := by
    unfold prattLabelDepthCircle
    exact Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have HC (p : ℕ) : Continuous (prattLabelDepthFourierError T c g p) := by
    unfold prattLabelDepthFourierError
    exact (((pratt_label_depth_poly_continuous g p).comp hC).div_const _).sub
      (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul (hC.sub continuous_const))))
  unfold prattLabelDepthMeanFourierError
  exact (continuous_finset_sum _ (fun p _=>(HC p).norm)).div_const _

theorem pratt_label_depth_mean_fourier_nonneg (g : ℕ→ℝ) (c T t : ℝ) :
    0≤prattLabelDepthMeanFourierError g c T t :=
  div_nonneg (Finset.sum_nonneg (fun p _=>norm_nonneg _)) (Nat.cast_nonneg _)

theorem pratt_labels_depth_mean_fourier_sqrt (H : PrattLabelsExternalH) :
    ∀ᶠ T : ℝ in atTop, ∀ g : ℕ→ℝ, (∀ q,q.Prime→|g q|≤1)→ ∀ c t : ℝ,
       prattLabelDepthMeanFourierError g c T t≤
        Real.sqrt (prattLabelDepthCenteredCut g c (Real.exp T) (prattLabelDepthCircle t))+
        (2/Real.log 2)*(2*T+6)/Real.exp T := by
  let B := 2/Real.log 2
  have hB : 0≤B := by unfold B; positivity
  filter_upwards [Real.tendsto_exp_atTop.eventually (pratt_label_depth_actual_normalization_replace H B hB),
    Real.tendsto_exp_atTop.eventually (pratt_labels_prime_count_real_lower H)] with T H₁ H₂
  intro g hg c t
  let u := Real.exp T
  let P := prattLabelExpPrimeCut u
  let z := prattLabelDepthCircle t
  let F := prattLabelDepthGenerating z g
  let a := prattLabelDepthFactor (z-1) u
  let X (p : ℕ) := ‖F p/(u:ℂ)-(c:ℂ)*a‖
  let Z := prattLabelDepthCenteredCut g c u z
  let E (p : ℕ) := ‖F p/(Real.log (p:ℝ):ℂ)-F p/(u:ℂ)‖
  have hU : 0<u := Real.exp_pos _
  have hN : 0<(P.card:ℝ) := (show (0:ℝ)<Real.exp u/(6*u) by positivity).trans_le H₂
  have hF (q : ℕ) (hq : q.Prime) : ‖F q‖≤B*Real.log (q:ℝ) :=
    (pratt_label_depth_generating_bound z (pratt_label_depth_circle_norm t).le g hg q hq).trans
      (pratt_label_vertices_log_upper q hq)
  have hA : a=Complex.exp ((T:ℂ)*(z-1)) := by
    unfold a prattLabelDepthFactor u
    rw [Real.log_exp,mul_comm]
  have hPt (p : ℕ) : ‖prattLabelDepthFourierError T c g p t‖≤X p+E p := by
    change ‖F p/(Real.log (p:ℝ):ℂ)-(c:ℂ)*Complex.exp ((T:ℂ)*(z-1))‖≤_
    rw [←hA,show F p/(Real.log (p:ℝ):ℂ)-(c:ℂ)*a=
      (F p/(u:ℂ)-(c:ℂ)*a)+(F p/(Real.log (p:ℝ):ℂ)-F p/(u:ℂ)) by ring]
    exact norm_add_le _ _
  have hX : (∑ p∈P,X p)/((P.card:ℝ))≤Real.sqrt Z := by
    have hSq : (∑ p∈P,∑ q∈({0}:Finset ℕ),(X p)^2)≤(P.card:ℝ)*Z := by
      simp only [Finset.sum_singleton]
      change (∑ p∈P,(X p)^2)≤(P.card:ℝ)*((∑ p∈P,(X p)^2)/(P.card:ℝ))
      field_simp [hN.ne']
    have h := pratt_label_coordinate_mean_abs P {0} (fun p _=>X p) Z
      (by exact_mod_cast hN) hSq
    simpa only [Finset.sum_singleton,Finset.card_singleton,Nat.cast_one,one_mul,
      abs_of_nonneg (norm_nonneg _),X] using h
  have hE : (∑ p∈P,E p)/((P.card:ℝ))≤B*(2*T+6)/u := by
    have h := H₁ F hF
    change _≤B*(2*Real.log u+6)/u at h
    unfold u at h ⊢
    simpa only [Real.log_exp] using h
  unfold prattLabelDepthMeanFourierError
  change (∑ p∈P,‖prattLabelDepthFourierError T c g p t‖)/((P.card:ℝ))≤_
  have HS := Finset.sum_le_sum (fun p (_:p∈P)=>hPt p)
  rw [Finset.sum_add_distrib] at HS
  exact (div_le_div_of_nonneg_right HS hN.le).trans
    (by rw [add_div]; exact add_le_add hX hE)

#print axioms pratt_label_depth_mean_fourier_continuous
#print axioms pratt_labels_depth_mean_fourier_sqrt
end
end Pratt
