import Suite.PrattResumeGEMTranslate

namespace Pratt
open MeasureTheory Set
noncomputable section

/-- The literal original infinite GEM update has a fixed probability
law with any prescribed mean; its actual raw second moment is present
explicitly, as needed for quadratic transport convergence. -/
theorem pratt_gem_actual_model_full_moments (c : ℝ) :
    ∃ (ν : Measure ℝ) (hν : IsProbabilityMeasure ν),
      Integrable id ν ∧ (∫ x,x ∂ν)=c ∧
      Integrable (fun x : ℝ=>x^2) ν ∧
      (∫ x : ℝ,x^2 ∂ν)=2-Real.pi^2/6+c^2 ∧
      (@prattGEMMarkedProduct ν hν).map prattGEMValue=ν := by
  obtain ⟨μ,hμ,C,F,V⟩ := pratt_gem_actual_model_exists
  letI := hμ
  let f (x : ℝ) := c+x
  have mf : Measurable f := measurable_const.add measurable_id
  let ν := μ.map f
  letI hν : IsProbabilityMeasure ν := isProbabilityMeasure_map mf.aemeasurable
  have iF : Integrable f μ := (integrable_const c).add C.1
  have iν : Integrable id ν :=
    (integrable_map_measure stronglyMeasurable_id.aestronglyMeasurable mf.aemeasurable).2 iF
  have iX : Integrable (fun x : ℝ=>x) μ := C.1
  have iLin : Integrable (fun x=>2*c*x) μ := C.1.const_mul (2*c)
  have iPoly : Integrable (fun x : ℝ=>x^2+2*c*x+c^2) μ :=
    (C.2.1.add iLin).add (integrable_const (c^2))
  have poly (x : ℝ) : f x^2=x^2+2*c*x+c^2 := by unfold f; ring
  have iF2 : Integrable (fun x=>f x^2) μ := by simpa only [poly] using iPoly
  have S {m : Measure ℝ} : AEStronglyMeasurable (fun x : ℝ=>x^2) m :=
    (continuous_id.pow 2).aestronglyMeasurable
  have M : (∫ x,x ∂ν)=c := by
    change (∫ x,id x ∂μ.map f)=c
    rw [integral_map mf.aemeasurable stronglyMeasurable_id.aestronglyMeasurable]
    change (∫ x,c+x ∂μ)=c
    rw [integral_add (integrable_const c) iX,C.2.2,add_zero]
    simp
  have V' : (∫ x : ℝ,x^2 ∂ν)=2-Real.pi^2/6+c^2 := by
    change (∫ x : ℝ,x^2 ∂μ.map f)=_
    rw [integral_map mf.aemeasurable S]
    change (∫ x,f x^2 ∂μ)=_
    simp_rw [poly]
    have iSum : Integrable (fun x : ℝ=>x^2+2*c*x) μ := C.2.1.add iLin
    rw [integral_add iSum (integrable_const (c^2)),integral_add C.2.1 iLin,
      integral_const_mul,V,C.2.2]
    simp
  exact ⟨ν,hν,iν,M,(integrable_map_measure S mf.aemeasurable).2 iF2,V',
    prattGEMFixed_translate μ c C.1 F⟩

end
end Pratt

#print axioms Pratt.pratt_gem_actual_model_full_moments
