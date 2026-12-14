import Suite.PrattResumeLabelDepthNearArc
namespace Pratt
open MeasureTheory Set
open scoped BigOperators Classical Interval
noncomputable section
set_option maxHeartbeats 2200000

theorem pratt_label_depth_factor_divide (z : ℂ) (u : ℝ) (hu : 0<u) :
    prattLabelDepthFactor z u/(u:ℂ)=prattLabelDepthFactor (z-1) u := by
  unfold prattLabelDepthFactor
  rw [show (z-1)*(Real.log u:ℂ)=z*(Real.log u:ℂ)+(-(Real.log u):ℝ) by push_cast; ring,
    Complex.exp_add,←Complex.ofReal_exp,Real.exp_neg,Real.exp_log hu]
  push_cast
  ring

/-- The true near-one complex generating means, uniformly in the phases
and probes, with the literal coefficient given by the tail integral. -/
theorem pratt_labels_depth_generating_mean_near_arc (H : PrattLabelsExternalH) (a : ℝ)
    (ha : 1/8<a) (ha' : a<1/2) :
    ∃ K : ℝ,0<K ∧ ∀ u : ℝ,4≤u → ∀ z : ℂ, ‖z‖≤1 → 7/8≤z.re →
      ∀ g : ℕ→ℝ,(∀ q,q.Prime→|g q|≤1) →
      let G := prattLabelDepthGenerating z g
      let C := prattLabelDepthLeadingCoefficient z G
      ‖prattLabelDepthModel G u-C*prattLabelDepthFactor z u‖≤K*u^(1-a) ∧
      ‖prattLabelDepthMean G u-z*C*prattLabelDepthFactor (z-1) u‖≤K*u^(-a) := by
  let B := 2/Real.log 2
  have hB : 0<B := by unfold B; positivity
  obtain ⟨E,hE,HE⟩:=pratt_labels_depth_mean_primitive_relation H a (by linarith) ha'
  obtain ⟨D,hD,HD⟩:=pratt_label_complex_model_primitive_bound B hB
  let L := E/(a-1/8)
  have hL : 0<L := by unfold L; exact div_pos hE (by linarith)
  refine ⟨E+D+L,by positivity,?_⟩
  intro u hu z hz hb g hg G C
  have hU : 0<u := by linarith
  have hGG (q : ℕ) (hq : q.Prime) : ‖G q‖≤B*Real.log (q:ℝ) :=
    (pratt_label_depth_generating_bound z hz g hg q hq).trans (pratt_label_vertices_log_upper q hq)
  have hT : ∀ t : ℝ,4≤t→‖prattLabelDepthError z G t‖≤E*t^(-a) :=
    fun t ht=>HE t ht z hz g hg
  have hA := pratt_label_depth_near_arc_primitive a B E (by linarith) hB hE G hGG z
    (by linarith) hT u hu
  change ‖prattLabelDepthPrimitive G u-C*prattLabelDepthFactor z u‖≤_ at hA
  have hE' : E/(a+z.re-1)≤L := by
    unfold L
    exact div_le_div_of_nonneg_left hE.le (by linarith) (by linarith)
  have hA' := hA.trans (mul_le_mul_of_nonneg_right hE' (by positivity : 0≤u^(1-a)))
  have hOne : 1≤u^(1-a) := Real.one_le_rpow (by linarith) (by linarith)
  constructor
  · have hS := HD G hGG u hU.le
    have he : prattLabelDepthModel G u-C*prattLabelDepthFactor z u=
        (prattLabelDepthModel G u-prattLabelDepthPrimitive G u)+
          (prattLabelDepthPrimitive G u-C*prattLabelDepthFactor z u) := by ring
    rw [he]
    refine (norm_add_le _ _).trans ((add_le_add hS hA').trans ?_)
    have hD' : D≤D*u^(1-a) := le_mul_of_one_le_right hD.le hOne
    nlinarith only [hD',mul_nonneg hE.le (show 0≤u^(1-a) by positivity)]
  · have he : prattLabelDepthMean G u-z*C*prattLabelDepthFactor (z-1) u =
      prattLabelDepthError z G u+z*(prattLabelDepthPrimitive G u-C*prattLabelDepthFactor z u)/(u:ℂ) := by
      rw [←pratt_label_depth_factor_divide z u hU]
      unfold prattLabelDepthError
      ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hU.le]
    have hB' : (‖z‖*‖prattLabelDepthPrimitive G u-C*prattLabelDepthFactor z u‖)/u≤L*u^(-a) := by
      calc
        _ ≤ (1*(L*u^(1-a)))/u := div_le_div_of_nonneg_right
          (mul_le_mul hz hA' (norm_nonneg _) (by norm_num)) hU.le
        _ = _ := by
          rw [one_mul,div_eq_mul_one_div (L*u^(1-a)) u,show 1/u=u^(-(1:ℝ)) by
            rw [one_div,Real.rpow_neg hU.le,Real.rpow_one] ]
          rw [mul_assoc,←Real.rpow_add hU,show 1-a+ -(1:ℝ)= -a by ring]
    refine (add_le_add (hT u hu) hB').trans ?_
    nlinarith only [mul_nonneg hD.le (show 0≤u^(-a) by positivity)]

#print axioms pratt_labels_depth_generating_mean_near_arc
end
end Pratt
