import Suite.PrattResumeLabelDepthMixedRecurrenceFull
import Suite.PrattResumeLabelDepthFarPairs
import Suite.PrattResumeLabelDepthActualStability
import Suite.PrattResumeLabelDepthSquareBase
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology Interval
noncomputable section
set_option maxHeartbeats 1700000

/-- The actual uniform far-arc second moments from §6, in their stronger two-frequency form. -/
theorem pratt_labels_depth_far_second_moment (H : PrattLabelsExternalH) :
    ∃ K : ℝ,0<K ∧ ∀ᶠ u : ℝ in atTop, ∀ z w : ℂ, ‖z‖≤1→‖w‖≤1→w.re≤7/8 →
      ∀ g h : ℕ→ℝ, (∀ q,q.Prime→|g q|≤1) → (∀ q,q.Prime→|h q|≤1) →
      ‖prattLabelDepthMean (fun p=>prattLabelDepthGenerating z g p*
        star (prattLabelDepthGenerating w h p)) u‖≤K*u^(7/8:ℝ) := by
  let B := 2/Real.log 2
  let s : ℝ := 7/8
  have hB : 0<B := by unfold B; positivity
  have hs : 0<s := by norm_num [s]
  obtain ⟨J,hJ,HJ⟩ := pratt_labels_depth_full_renewal H (9/20) (3/5)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨A,hA,HA⟩ := pratt_labels_depth_far_pair_model H
  obtain ⟨R,HR⟩ := eventually_atTop.mp (HJ.and (eventually_ge_atTop (4:ℝ)))
  have hR₄ : 4≤R := (HR R le_rfl).2
  have hR : 1≤R := by linarith
  let L := J+A
  let C := (4*B^2*Real.log 2*(1+R))*R
  have hL : 0≤L := by unfold L; positivity
  have hC : 0≤C := by unfold C; positivity
  refine ⟨C+L/s+L+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop R] with u hu
  intro z w hz hw hArc g h hg hh
  let F := prattLabelDepthGenerating z g
  let G := prattLabelDepthGenerating w h
  let Y := fun p=>F p*star (G p)
  let b := z*star w
  have hb : ‖b‖≤1 := by
    unfold b
    rw [norm_mul,norm_star]
    exact (mul_le_mul hz hw (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hErr (v : ℝ) (hv : R≤v) :
      ‖prattLabelDepthError b Y v‖≤L*v^s := by
    let P := prattLabelComplexAllPairsModel ⌊Real.exp v⌋₊ F G
    let T := prattLabelDepthPrimitive Y v
    let V := prattLabelDepthMean Y v
    have hV₄ : 4≤v := hR₄.trans hv
    have hV : 0<v := by linarith
    have hMain : ‖V-b*((T+P)/(v:ℂ))‖≤J*v^(3/5:ℝ) := (HR v hv).1 z w hz hw g h hg hh
    have hPair : ‖P‖≤A*v^(15/8:ℝ) := HA v hV₄ z w hz hw hArc g h hg hh
    have hT : ‖b*(P/(v:ℂ))‖≤A*v^s := by
      rw [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hV]
      refine (mul_le_mul hb (div_le_div_of_nonneg_right hPair hV.le)
        (by positivity) zero_le_one).trans_eq ?_
      rw [one_mul,show (15/8:ℝ)=s+1 by norm_num [s],Real.rpow_add hV,Real.rpow_one]
      field_simp [hV.ne']
      ring
    have hJ' : J*v^(3/5:ℝ)≤J*v^s :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (hR.trans hv) (by norm_num [s])) hJ.le
    have he : V-b*T/(v:ℂ)=(V-b*((T+P)/(v:ℂ)))+b*(P/(v:ℂ)) := by ring
    change ‖V-b*T/(v:ℂ)‖≤_
    rw [he]
    exact (norm_add_le _ _).trans ((add_le_add (hMain.trans hJ') hT).trans_eq (by unfold L; ring))
  have hY (q : ℕ) (hq : q.Prime) : ‖Y q‖≤B^2*Real.log (q:ℝ)^2 := by
    have H₁ := (pratt_label_depth_generating_bound z hz g hg q hq).trans (pratt_label_vertices_log_upper q hq)
    have H₂ := (pratt_label_depth_generating_bound w hw h hh q hq).trans (pratt_label_vertices_log_upper q hq)
    have hl : 0≤Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast hq.one_lt.le)
    unfold Y
    rw [norm_mul,norm_star]
    exact (mul_le_mul H₁ H₂ (norm_nonneg _) (mul_nonneg hB.le hl)).trans_eq (by ring)
  have hC' : ‖prattLabelDepthPrimitive Y R‖≤C :=
    pratt_label_depth_square_base_primitive Y B hB hY R (by linarith)
  have hNow := pratt_label_depth_actual_renewal_stability Y b hb s R L hs hR hL hErr u hu
  exact hNow.trans (mul_le_mul_of_nonneg_right (by linarith [hC']) (Real.rpow_nonneg (by linarith) _))

#print axioms pratt_labels_depth_far_second_moment
end
end Pratt
