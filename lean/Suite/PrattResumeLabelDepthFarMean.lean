import Suite.PrattResumeLabelDepthFarArc
namespace Pratt
open MeasureTheory Set
open scoped BigOperators Classical Interval
noncomputable section
set_option maxHeartbeats 2300000

theorem pratt_label_depth_primitive_norm_bound (F : ℕ→ℂ) (B : ℝ) (hB : 0<B)
    (hF : ∀ q,q.Prime→‖F q‖≤B*Real.log (q:ℝ)) (u : ℝ) (hu : 0≤u) :
    ‖prattLabelDepthPrimitive F u‖≤(8*B*Real.log 2)*u := by
  have hBnd (t : ℝ) (ht : 0≤t) : ‖prattLabelDepthMean F t‖≤8*B*Real.log 2 := by
    have he := pratt_label_depth_mean_coordinates F t
    have hR (q : ℕ) (hq : q.Prime) : |(F q).re|≤B*Real.log (q:ℝ) :=
      (Complex.abs_re_le_norm _).trans (hF q hq)
    have hI (q : ℕ) (hq : q.Prime) : |(F q).im|≤B*Real.log (q:ℝ) :=
      (Complex.abs_im_le_norm _).trans (hF q hq)
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [he.1,he.2]
    exact (add_le_add (pratt_label_renewal_arbitrary_profile _ B hB hR t ht)
      (pratt_label_renewal_arbitrary_profile _ B hB hI t ht)).trans_eq (by ring)
  rw [pratt_label_depth_primitive_exact F B hB hF u hu,intervalIntegral.integral_of_le hu]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hI := (intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mp
    (pratt_label_depth_mean_interval_integrable_all F B hB hF 0 u)
  have hC : IntegrableOn (fun _ : ℝ=>8*B*Real.log 2) (Ioc 0 u) :=
    integrableOn_const.mpr (Or.inr (measure_Ioc_lt_top))
  have hOrd : ∀ᵐ t ∂volume.restrict (Ioc 0 u),‖prattLabelDepthMean F t‖≤8*B*Real.log 2 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall (fun t ht=>hBnd t ht.1.le)
  exact (integral_mono_ae hI.norm hC hOrd).trans_eq (by
    rw [←intervalIntegral.integral_of_le hu,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    ring)

theorem pratt_labels_depth_generating_mean_far_arc (H : PrattLabelsExternalH) (a : ℝ)
    (ha : 1/8<a) (ha' : a<1/2) :
    ∃ K : ℝ,0<K ∧ ∀ u : ℝ,4≤u → ∀ z : ℂ, ‖z‖≤1 → z.re≤7/8 →
      ∀ g : ℕ→ℝ,(∀ q,q.Prime→|g q|≤1) →
      ‖prattLabelDepthModel (prattLabelDepthGenerating z g) u‖≤K*u^(7/8:ℝ) := by
  let B := 2/Real.log 2
  let J := (8*B*Real.log 2)*4
  let r : ℝ := 7/8
  have hB : 0<B := by unfold B; positivity
  have hJ : 0<J := by unfold J; positivity
  obtain ⟨E,hE,HE⟩:=pratt_labels_depth_mean_primitive_relation H a (by linarith) ha'
  obtain ⟨D,hD,HD⟩:=pratt_label_complex_model_primitive_bound B hB
  let L := J+E*(4:ℝ)^(1-a-r)/(a+r-1)
  have hL : 0<L := by
    unfold L
    have hr : 0<a+r-1 := by unfold r; linarith
    positivity
  refine ⟨D+L,by positivity,?_⟩
  intro u hu z hz hb g hg
  let G := prattLabelDepthGenerating z g
  have hU : 0<u := by linarith
  have hGG (q : ℕ) (hq : q.Prime) : ‖G q‖≤B*Real.log (q:ℝ) :=
    (pratt_label_depth_generating_bound z hz g hg q hq).trans (pratt_label_vertices_log_upper q hq)
  have hI := pratt_label_depth_far_arc_primitive a B E J r (by linarith) hB hE hJ.le
    (by norm_num [r]) (by unfold r; linarith) G hGG z hb
    (pratt_label_depth_primitive_norm_bound G B hB hGG 4 (by norm_num))
    (fun t ht=>HE t ht z hz g hg) u hu
  change ‖prattLabelDepthPrimitive G u‖≤L*u^r at hI
  have hS := HD G hGG u hU.le
  have he : prattLabelDepthModel G u=(prattLabelDepthModel G u-prattLabelDepthPrimitive G u)+
    prattLabelDepthPrimitive G u := by ring
  change ‖prattLabelDepthModel G u‖≤(D+L)*u^r
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add hS hI).trans ?_)
  have hD' : D≤D*u^r := le_mul_of_one_le_right hD.le (Real.one_le_rpow (by linarith) (by norm_num [r]))
  nlinarith only [hD']

#print axioms pratt_labels_depth_generating_mean_far_arc
end
end Pratt
