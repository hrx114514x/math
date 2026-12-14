import Suite.PrattResumeGEMTranslate
import Suite.PrattResumeGEMUnique

namespace Pratt
open MeasureTheory
noncomputable section

/-- A finite-second-moment fixed law of mean β is literally the
translation of the centered original GEM law, not another law
having the same first two moments. -/
theorem pratt_gem_actual_fixed_is_literal_translate
    (ν μ : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (β : ℝ)
    (iν : Integrable id ν) (jν : Integrable (fun x : ℝ=>x^2) ν)
    (mν : (∫ x,x ∂ν)=β) (fν : (prattGEMMarkedProduct ν).map prattGEMValue=ν)
    (cμ : PrattCenteredLaw μ) (fμ : (prattGEMMarkedProduct μ).map prattGEMValue=μ) :
    ν=μ.map (fun z=>β+z) := by
  let f (z : ℝ) := -β+z
  have fm : Measurable f := measurable_const.add measurable_id
  let η := ν.map f
  letI : IsProbabilityMeasure η := isProbabilityMeasure_map fm.aemeasurable
  have xI : Integrable (fun z : ℝ=>z) ν := iν
  have hF : Integrable f ν := (integrable_const (-β)).add xI
  have hQuad : Integrable (fun z : ℝ=>z^2+(-2*β)*z+β^2) ν :=
    (jν.add (xI.const_mul (-2*β))).add (integrable_const (β^2))
  have hSquare : Integrable (fun z=>f z^2) ν := by
    have hf (z : ℝ) : f z^2=z^2+(-2*β)*z+β^2 := by dsimp [f]; ring
    simpa only [hf] using hQuad
  have hI : Integrable id η :=
    (integrable_map_measure stronglyMeasurable_id.aestronglyMeasurable fm.aemeasurable).2 hF
  have hJ : Integrable (fun z : ℝ=>z^2) η :=
    (integrable_map_measure (continuous_id.pow 2).stronglyMeasurable.aestronglyMeasurable
      fm.aemeasurable).2 hSquare
  have hMean : (∫ z,z ∂η)=0 := by
    change (∫ z,id z ∂ν.map f)=0
    rw [integral_map fm.aemeasurable stronglyMeasurable_id.aestronglyMeasurable]
    change (∫ z,(-β)+z ∂ν)=0
    rw [integral_add (integrable_const (-β)) xI,integral_const,mν]
    simp
  have hFix : (prattGEMMarkedProduct η).map prattGEMValue=η :=
    prattGEMFixed_translate ν (-β) iν fν
  have E : η=μ := pratt_gem_centered_law_unique η μ ⟨hI,hJ,hMean⟩ cμ hFix fμ
  rw [← E]
  have gm : Measurable (fun z : ℝ=>β+z) := measurable_const.add measurable_id
  unfold η
  rw [Measure.map_map gm fm]
  have eq : (fun z : ℝ=>β+z)∘f=id := by
    funext z
    change β+(-β+z)=z
    ring
  rw [eq,Measure.map_id]

#print axioms pratt_gem_actual_fixed_is_literal_translate
end
end Pratt
