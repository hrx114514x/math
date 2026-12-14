import Suite.PrattResumeLabelDepthFirst
import Suite.PrattResumeLabelArbitraryRenewalBounds
namespace Pratt
open scoped BigOperators Classical Interval
noncomputable section
set_option maxHeartbeats 2600000

def prattLabelDepthPrimitive (F : ℕ→ℂ) (u : ℝ) : ℂ :=
  ⟨(∫ t in (0:ℝ)..u,prattLabelRenewalProfile (fun q=>(F q).re) t),
    (∫ t in (0:ℝ)..u,prattLabelRenewalProfile (fun q=>(F q).im) t)⟩

theorem pratt_label_complex_model_primitive_bound (B : ℝ) (hB : 0<B) :
    ∃ D : ℝ,0<D ∧ ∀ F : ℕ→ℂ,(∀ q,q.Prime→‖F q‖≤B*Real.log (q:ℝ)) →
      ∀ u : ℝ,0≤u → ‖prattLabelDepthModel F u-prattLabelDepthPrimitive F u‖≤D := by
  let A := 4*B*Real.log 2
  let E := (4*B)*(∑' n : ℕ,1/(n:ℝ)^(3/2:ℝ))
  have hA : 0<A := by unfold A; positivity
  have hE : 0≤E := by unfold E; positivity
  refine ⟨2*(A+E),by positivity,?_⟩
  intro F hF u hu
  let R := fun q : ℕ=>(F q).re
  let I := fun q : ℕ=>(F q).im
  have hR (q : ℕ) (hq : q.Prime) : |R q|≤B*Real.log (q:ℝ) :=
    (Complex.abs_re_le_norm _).trans (hF q hq)
  have hI (q : ℕ) (hq : q.Prime) : |I q|≤B*Real.log (q:ℝ) :=
    (Complex.abs_im_le_norm _).trans (hF q hq)
  have hRe :
      (prattLabelDepthModel F u-prattLabelDepthPrimitive F u).re=
        prattLabelRenewalProfile R u+prattLabelRenewalCorrection R u := by
    rw [Complex.sub_re]
    change (prattLabelDepthModel F u).re-(∫ t in (0:ℝ)..u,prattLabelRenewalProfile R t)=_
    rw [show (prattLabelDepthModel F u).re=prattLabelPrimeChildModel ⌊Real.exp u⌋₊ R by
      simp only [prattLabelDepthModel,prattLabelExpPrimeCut,prattLabelPrimeChildModel,
        Complex.re_sum,Complex.div_ofReal_re,pratt_label_divisor_coordinate_re,R] ]
    rw [pratt_label_renewal_partial_source R u hu]
    ring
  have hIm :
      (prattLabelDepthModel F u-prattLabelDepthPrimitive F u).im=
        prattLabelRenewalProfile I u+prattLabelRenewalCorrection I u := by
    rw [Complex.sub_im]
    change (prattLabelDepthModel F u).im-(∫ t in (0:ℝ)..u,prattLabelRenewalProfile I t)=_
    rw [show (prattLabelDepthModel F u).im=prattLabelPrimeChildModel ⌊Real.exp u⌋₊ I by
      simp only [prattLabelDepthModel,prattLabelExpPrimeCut,prattLabelPrimeChildModel,
        Complex.im_sum,Complex.div_ofReal_im,pratt_label_divisor_coordinate_im,I] ]
    rw [pratt_label_renewal_partial_source I u hu]
    ring
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [hRe,hIm]
  calc
    _ ≤ (|prattLabelRenewalProfile R u|+|prattLabelRenewalCorrection R u|)+
        (|prattLabelRenewalProfile I u|+|prattLabelRenewalCorrection I u|) :=
      add_le_add (abs_add_le _ _) (abs_add_le _ _)
    _ ≤ (A+E)+(A+E) := add_le_add
      (add_le_add (pratt_label_renewal_arbitrary_profile R B hB hR u hu)
        (pratt_label_renewal_arbitrary_correction R B hB hR u))
      (add_le_add (pratt_label_renewal_arbitrary_profile I B hB hI u hu)
        (pratt_label_renewal_arbitrary_correction I B hB hI u))
    _ = _ := by ring

theorem pratt_labels_depth_mean_primitive_relation (H : PrattLabelsExternalH)
    (a : ℝ) (ha : 0<a) (ha' : a<1/2) :
    ∃ K : ℝ,0<K ∧ ∀ u : ℝ,4≤u → ∀ z : ℂ,‖z‖≤1 →
      ∀ g : ℕ→ℝ,(∀ q,q.Prime→|g q|≤1) →
      let G := prattLabelDepthGenerating z g
      ‖prattLabelDepthMean G u-z*prattLabelDepthPrimitive G u/(u:ℂ)‖≤K*u^(-a) := by
  let B := 2/Real.log 2
  have hB : 0<B := by unfold B; positivity
  obtain ⟨K,hK,HK⟩:=pratt_labels_depth_first_relation H a ha ha'
  obtain ⟨D,hD,HD⟩:=pratt_label_complex_model_primitive_bound B hB
  refine ⟨K+D,by positivity,?_⟩
  intro u hu z hz g hg G
  have hU : 0<u := by linarith
  have hg' (q : ℕ) (hq : q.Prime) : ‖G q‖≤B*Real.log (q:ℝ) :=
    (pratt_label_depth_generating_bound z hz g hg q hq).trans (pratt_label_vertices_log_upper q hq)
  have hPrim := HD G hg' u hU.le
  have he : prattLabelDepthMean G u-z*prattLabelDepthPrimitive G u/(u:ℂ)=
      (prattLabelDepthMean G u-z*prattLabelDepthModel G u/(u:ℂ))+
        z*(prattLabelDepthModel G u-prattLabelDepthPrimitive G u)/(u:ℂ) := by ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hU.le]
  have hT : (‖z‖*‖prattLabelDepthModel G u-prattLabelDepthPrimitive G u‖)/u≤D*u^(-a) := by
    calc
      _ ≤ (1*D)/u := div_le_div_of_nonneg_right
        (mul_le_mul hz hPrim (norm_nonneg _) (by norm_num)) hU.le
      _ ≤ _ := by
        rw [one_mul,div_eq_mul_one_div D u,show 1/u=u^(-(1:ℝ)) by rw [one_div,Real.rpow_neg hU.le,Real.rpow_one] ]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) hD.le
  exact (add_le_add (HK u hu z hz g hg) hT).trans_eq (by ring)

#print axioms pratt_label_complex_model_primitive_bound
#print axioms pratt_labels_depth_mean_primitive_relation
end
end Pratt
