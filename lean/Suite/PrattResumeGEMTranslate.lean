import Suite.PrattResumeBinaryActualGEM
namespace Pratt
open Filter MeasureTheory Set
open scoped ENNReal BigOperators Topology
noncomputable section
set_option maxHeartbeats 1100000

def prattGEMTranslate (c : ℝ) (x : (ℕ→ℝ)×(ℕ→ℝ)) : (ℕ→ℝ)×(ℕ→ℝ) :=
  (x.1,fun n=>c+x.2 n)

theorem prattGEMTranslate_measurable (c : ℝ) : Measurable (prattGEMTranslate c) :=
  measurable_id.prodMap (measurable_pi_lambda _ fun n=>measurable_const.add (measurable_pi_apply n))

theorem prattGEMTranslate_preserving (ν : Measure ℝ) [IsProbabilityMeasure ν] (c : ℝ) :
    MeasurePreserving (prattGEMTranslate c) (prattGEMMarkedProduct ν)
      (letI : IsProbabilityMeasure (ν.map (fun z=>c+z)) :=
        isProbabilityMeasure_map (measurable_const.add measurable_id).aemeasurable
       prattGEMMarkedProduct (ν.map (fun z=>c+z))) := by
  have hm : Measurable (fun z : ℝ=>c+z) := measurable_const.add measurable_id
  refine ⟨prattGEMTranslate_measurable c,?_⟩
  change (prattGEMMarkedProduct ν).map (Prod.map id (fun (x : ℕ→ℝ) n=>c+x n))=_
  unfold prattGEMMarkedProduct
  rw [←Measure.map_prod_map _ _ measurable_id
     (measurable_pi_lambda _ fun n=>measurable_const.add (measurable_pi_apply n)),Measure.map_id,
    pratt_infinitePi_map_coordinate ν (fun z=>c+z) hm]
  rfl

theorem prattGEMValue_translate_ae (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (iν : Integrable id ν) (c : ℝ) :
    ∀ᵐ x ∂prattGEMMarkedProduct ν, prattGEMValue (prattGEMTranslate c x)=c+prattGEMValue x := by
  have p : MeasurePreserving (Prod.fst : (ℕ→ℝ)×(ℕ→ℝ)→(ℕ→ℝ)) (prattGEMMarkedProduct ν)
      prattWalkUniformProduct := ⟨measurable_fst,by simp [prattGEMMarkedProduct]⟩
  filter_upwards [p.quasiMeasurePreserving.ae pratt_label_stick_mass_sums_one,
    pratt_gem_weighted_marks_abs_summable ν iν] with x hw hz
  have h : (∑' n,prattLabelStickWeight x.1 n*(c+x.2 n))=
      c+(∑' n,prattLabelStickWeight x.1 n*x.2 n) := by
    simp_rw [mul_add]
    rw [(hw.summable.mul_right c).tsum_add hz.of_norm,tsum_mul_right,hw.tsum_eq,one_mul]
  unfold prattGEMValue
  change 1+(∑' n,binaryTollLog (prattLabelStickWeight x.1 n))+
      (∑' n,prattLabelStickWeight x.1 n*(c+x.2 n))=
      c+(1+(∑' n,binaryTollLog (prattLabelStickWeight x.1 n))+
        (∑' n,prattLabelStickWeight x.1 n*x.2 n))
  rw [h]
  ring

theorem prattGEMFixed_translate (ν : Measure ℝ) [IsProbabilityMeasure ν] (c : ℝ)
    (iν : Integrable id ν) (fix : (prattGEMMarkedProduct ν).map prattGEMValue=ν) :
    letI : IsProbabilityMeasure (ν.map (fun z=>c+z)) :=
      isProbabilityMeasure_map (measurable_const.add measurable_id).aemeasurable
    (prattGEMMarkedProduct (ν.map (fun z=>c+z))).map prattGEMValue=ν.map (fun z=>c+z) := by
  have hm : Measurable (fun z : ℝ=>c+z) := measurable_const.add measurable_id
  rw [←(prattGEMTranslate_preserving ν c).map_eq,
    Measure.map_map prattGEMValue_measurable (prattGEMTranslate_measurable c)]
  have e : prattGEMValue ∘ prattGEMTranslate c =ᵐ[prattGEMMarkedProduct ν]
      (fun z : ℝ=>c+z) ∘ prattGEMValue := prattGEMValue_translate_ae ν iν c
  rw [Measure.map_congr e,←Measure.map_map hm prattGEMValue_measurable,fix]

theorem pratt_gem_actual_model_exists_at_mean (c : ℝ) :
    ∃ (ν : Measure ℝ) (hν : IsProbabilityMeasure ν),
      Integrable id ν ∧ (∫ x,x ∂ν)=c ∧
      (@prattGEMMarkedProduct ν hν).map prattGEMValue=ν ∧
      (∫ x : ℝ,(x-c)^2 ∂ν)=2-Real.pi^2/6 := by
  obtain ⟨μ,hμ,cent,fix,var⟩ := pratt_gem_actual_model_exists
  letI := hμ
  let f (x : ℝ) := c+x
  have mf : Measurable f := measurable_const.add measurable_id
  let ν := μ.map f
  letI hν : IsProbabilityMeasure ν := isProbabilityMeasure_map mf.aemeasurable
  have if' : Integrable f μ := (integrable_const c).add cent.1
  have iν : Integrable id ν :=
    (integrable_map_measure stronglyMeasurable_id.aestronglyMeasurable mf.aemeasurable).2 if'
  have Mean : (∫ x,x ∂ν)=c := by
    change (∫ x,x ∂μ.map f)=c
    have e := (integral_map mf.aemeasurable stronglyMeasurable_id.aestronglyMeasurable (μ:=μ))
    exact e.trans (by
      have e' := integral_add (integrable_const (μ:=μ) c) cent.1
      refine e'.trans ?_
      change (∫ _ : ℝ,c ∂μ)+(∫ x,x ∂μ)=c
      rw [cent.2.2,add_zero]
      simp)
  have Var : (∫ x : ℝ,(x-c)^2 ∂ν)=2-Real.pi^2/6 := by
    change (∫ x : ℝ,(x-c)^2 ∂μ.map f)=_
    have m : StronglyMeasurable (fun x : ℝ=>(x-c)^2) :=
      ((continuous_id.sub continuous_const).pow 2).stronglyMeasurable
    rw [integral_map mf.aemeasurable m.aestronglyMeasurable]
    exact (integral_congr_ae (ae_of_all _ fun x=>show (f x-c)^2=x^2 by unfold f; ring)).trans var
  exact ⟨ν,hν,iν,Mean,prattGEMFixed_translate μ c cent.1 fix,Var⟩

#print axioms prattGEMFixed_translate
#print axioms pratt_gem_actual_model_exists_at_mean
end
end Pratt
