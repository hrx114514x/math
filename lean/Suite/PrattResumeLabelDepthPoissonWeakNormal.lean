import Suite.PrattResumeLabelDepthTrigCentralLimit
import Suite.PrattResumeLabelDepthCentralDifference
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 2000000

/-- Weak convergence of the centered, variance-normalized Poisson law
to the standard normal, tested on every bounded continuous function.
No external CLT or convergence criterion is assumed. -/
theorem pratt_label_depth_poisson_weak_normal (f : ℝ→ℂ) (hf : Continuous f)
    (N : ℝ) (hN : 0≤N) (hF : ∀ x,‖f x‖≤N) :
    Tendsto (prattLabelPoissonCentralMean f) atTop (𝓝 (prattLabelNormalMean f)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  rw [tendsto_order]
  constructor
  · intro b hb
    exact Eventually.of_forall (fun _=>hb.trans_le (norm_nonneg _))
  · intro b hb
    let ε := b/8
    let M := prattLabelNormalSecond
    have hm : 0≤M := pratt_label_normal_second_nonneg
    have hε : 0<ε := by unfold ε; positivity
    have h0 : Tendsto (fun R : ℝ=>(2*N+ε)*(1+M)/R^2) atTop (𝓝 0) := by
      have H := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2)).const_mul ((2*N+ε)*(1+M))
      simp only [mul_zero] at H
      refine H.congr' ?_
      filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
      rw [Real.rpow_neg hR,Real.rpow_two,div_eq_mul_inv]
    obtain ⟨R,hR,hSmall⟩ := ((eventually_gt_atTop (0:ℝ)).and
      (h0.eventually (eventually_lt_nhds (by linarith : 0<b/4)))).exists
    obtain ⟨a,hClose,hBound⟩:=pratt_label_depth_bounded_trig_approx R N ε hR hε f hf hF
    let q := prattTrigTest R a
    let V := (2*N+ε)/R^2
    have hV : 0≤V := by unfold V; positivity
    have hMV : V*(1+M)<b/4 := by
      unfold V
      exact (show (2*N+ε)/R^2*(1+M)=(2*N+ε)*(1+M)/R^2 by ring).trans_lt hSmall
    have hD (x : ℝ) : ‖f x-q x‖≤ε+V*x^2 := by
      by_cases H : |x|≤R
      · exact (hClose x H).trans (le_add_of_nonneg_right (mul_nonneg hV (sq_nonneg _)))
      · have hPow : R^2≤x^2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ hR.le (le_of_not_ge H) 2
        have hVal : 2*N+ε≤V*x^2 := by
          have he : V*R^2=2*N+ε := by unfold V; field_simp [hR.ne']
          rw [←he]
          exact mul_le_mul_of_nonneg_left hPow hV
        have hSum := (norm_sub_le (f x) (q x)).trans (add_le_add (hF x) (hBound x))
        exact ((hSum.trans_eq (by ring)).trans hVal).trans (le_add_of_nonneg_left hε.le)
    have hG := pratt_label_normal_central_test_difference f q hf (pratt_label_trig_test_continuous R a)
      N (N+ε) ε V hF hBound hD
    have hL := tendsto_iff_norm_sub_tendsto_zero.mp (pratt_label_poisson_central_trig_limit R a)
    filter_upwards [eventually_gt_atTop (0:ℝ),
      hL.eventually (eventually_lt_nhds (by linarith : (0:ℝ)<b/4))] with T hT hCloseT
    have hP := pratt_label_poisson_central_test_difference T hT f q N (N+ε) ε V hF hBound hD
    have he : prattLabelPoissonCentralMean f T-prattLabelNormalMean f =
      (prattLabelPoissonCentralMean f T-prattLabelPoissonCentralMean q T)+
        (prattLabelPoissonCentralMean q T-prattLabelNormalMean q)-
        (prattLabelNormalMean f-prattLabelNormalMean q) := by ring
    rw [he]
    refine ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add hP hCloseT.le)) hG)).trans_lt ?_
    unfold ε at *
    change _≤_ at hG
    change V*(1+prattLabelNormalSecond)<b/4 at hMV
    linarith

#print axioms pratt_label_depth_poisson_weak_normal
end
end Pratt
