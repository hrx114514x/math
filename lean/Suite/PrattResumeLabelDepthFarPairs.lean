import Suite.PrattResumeLabelDepthPairBound
import Suite.PrattResumeLabelDepthFarMean
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology Interval
noncomputable section
set_option maxHeartbeats 1500000

theorem pratt_labels_depth_far_pair_model (H : PrattLabelsExternalH) :
    ∃ K : ℝ,0<K ∧ ∀ u≥4, ∀ z w : ℂ, ‖z‖≤1→‖w‖≤1→w.re≤7/8 →
      ∀ g h : ℕ→ℝ, (∀ q,q.Prime→|g q|≤1) → (∀ q,q.Prime→|h q|≤1) →
      ‖prattLabelComplexAllPairsModel ⌊Real.exp u⌋₊
        (prattLabelDepthGenerating z g) (prattLabelDepthGenerating w h)‖≤K*u^(15/8:ℝ) := by
  let B := 2/Real.log 2
  have hB : 0<B := by unfold B; positivity
  obtain ⟨L,hL,HL⟩:=pratt_label_depth_model_variation B hB
  obtain ⟨D,hD,HD⟩:=pratt_labels_depth_generating_mean_far_arc H (2/5) (by norm_num) (by norm_num)
  refine ⟨2*L*(D+5*L),by positivity,?_⟩
  intro u hu z w hz hw hArc g h hg hh
  let F := prattLabelDepthGenerating z g
  let G := prattLabelDepthGenerating w h
  have hU : 0≤u := by linarith
  have hP : 1≤u^(7/8:ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hF (q : ℕ) (hq : q.Prime) : ‖F q‖≤B*Real.log (q:ℝ) :=
    (pratt_label_depth_generating_bound z hz g hg q hq).trans (pratt_label_vertices_log_upper q hq)
  have hG (q : ℕ) (hq : q.Prime) : ‖G q‖≤B*Real.log (q:ℝ) :=
    (pratt_label_depth_generating_bound w hw h hh q hq).trans (pratt_label_vertices_log_upper q hq)
  have hGG (v : ℝ) (hv : v∈Icc 0 u) :
      ‖prattLabelDepthModel G v‖≤(D+5*L)*u^(7/8:ℝ) := by
    by_cases H₄ : 4≤v
    · have H := HD v H₄ w hw hArc h hh
      have he := Real.rpow_le_rpow hv.1 hv.2 (by norm_num : 0≤(7/8:ℝ))
      exact H.trans ((mul_le_mul_of_nonneg_left he hD.le).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)))
    · unfold prattLabelDepthModel
      refine (norm_sum_le _ _).trans ((HL v hv.1 G hG).trans ?_)
      have H₀ : L*(1+v)≤5*L := by nlinarith only [mul_nonneg hL.le (show 0≤4-v by linarith)]
      exact H₀.trans ((le_add_of_nonneg_left hD.le).trans
        (le_mul_of_one_le_right (by positivity) hP))
  have hFV := HL u hU F hF
  have hAct := pratt_label_depth_pair_uniform_bound hU (by positivity : 0≤(D+5*L)*u^(7/8:ℝ)) F G hFV hGG
  have hM : L*(1+u)≤2*L*u := by nlinarith only [mul_nonneg hL.le (show 0≤u-1 by linarith)]
  refine hAct.trans ((mul_le_mul_of_nonneg_right hM (by positivity)).trans_eq ?_)
  rw [show (15/8:ℝ)=1+7/8 by norm_num,Real.rpow_add (by linarith : 0<u),Real.rpow_one]
  ring

#print axioms pratt_labels_depth_far_pair_model
end
end Pratt
