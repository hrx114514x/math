import Suite.PrattResumeBinaryIIDFixedPoint
import Suite.PrattResumeBinaryLawUniqueness
namespace Pratt
open MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1100000

/-- The binary model has a unique centered finite-variance law, built on
the actual infinitely many independent uniform coordinates. -/
theorem pratt_binary_centered_fixed_law :
    ∃! ν : Measure ℝ, IsProbabilityMeasure ν ∧ PrattCenteredLaw ν ∧ prattBinaryLawStep ν=ν := by
  obtain ⟨Z,hZ⟩ := pratt_tree_centered_fixed_point
  let z : PrattTree→ℝ := Z.1
  let ν := prattTreeLaw.map z
  have hz : Measurable z := (Lp.stronglyMeasurable Z.1).measurable
  have ae : z=ᵐ[prattTreeLaw] prattTreeStepFun z := by
    have h := prattTreeStep_coe Z
    rw [hZ] at h
    exact h
  have hm : prattTreeLaw.map (prattTreeStepFun z)=ν := Measure.map_congr ae.symm
  have hν : IsProbabilityMeasure ν := isProbabilityMeasure_map hz.aemeasurable
  letI := hν
  have c1 : (∫ u,u ∂ν)=0 := by
    unfold ν
    exact (integral_map hz.aemeasurable stronglyMeasurable_id.aestronglyMeasurable).trans Z.2
  have i1 : Integrable id ν :=
    (integrable_map_measure stronglyMeasurable_id.aestronglyMeasurable hz.aemeasurable).2
      ((Lp.memLp Z.1).integrable (by norm_num))
  have i2 : Integrable (fun t : ℝ=>t^2) ν :=
    (integrable_map_measure (continuous_id.pow 2).stronglyMeasurable.aestronglyMeasurable hz.aemeasurable).2
      (Lp.memLp Z.1).integrable_sq
  have cen : PrattCenteredLaw ν := ⟨i1,i2,c1⟩
  have fν : prattBinaryLawStep ν=ν := by
    rw [←pratt_law_pushforward prattTreeLaw z hz]
    have h := Measure.map_map (prattModelT_measurable hz) binaryTreeSplit_measurable
      (μ:=prattTreeLaw)
    rw [binaryTreeSplit_preserving.map_eq] at h
    exact h.trans hm
  refine ⟨ν,⟨hν,cen,fν⟩,?_⟩
  rintro w ⟨hw,cw,fw⟩
  letI := hw
  exact pratt_binary_centered_law_unique w ν cw cen fw fν

theorem pratt_binary_fixed_law_variance (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (c : PrattCenteredLaw ν) (f : prattBinaryLawStep ν=ν) :
    (∫ x : ℝ,x^2 ∂ν)=2-Real.pi^2/6 := by
  apply pratt_binary_variance_of_centered_fixed_model
  have h := (pratt_binary_model_variance_recursion ν id c.1 c.2.1 c.2.2).2.2.2
  unfold prattBinaryLawStep at f
  have e := integral_map (prattModelT_measurable measurable_id).aemeasurable
    (continuous_id.pow 2).stronglyMeasurable.aestronglyMeasurable
    (μ:=prattBinaryUnitUniform.prod (ν.prod ν))
  rw [f] at e
  exact e.trans h

#print axioms pratt_binary_centered_fixed_law
#print axioms pratt_binary_fixed_law_variance
end
end Pratt
