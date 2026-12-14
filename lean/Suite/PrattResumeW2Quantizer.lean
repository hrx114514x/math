import Suite.PrattResumeW2FiniteMeshCost
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace Pratt
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
noncomputable section

/-- Deterministic quantization gives an admissible coupling in both
directions at the exact displacement cost. -/
theorem pratt_deterministic_quadratic_cost (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (q : ℝ→ℝ) (hq : Measurable q) (I : Integrable (fun x=>(x-q x)^2) μ) :
    let e := ∫ x,(x-q x)^2 ∂μ
    e∈prattQuadraticCouplingCosts μ (μ.map q) ∧
      e∈prattQuadraticCouplingCosts (μ.map q) μ := by
  let J := μ.map (fun x=>(x,q x))
  let K := μ.map (fun x=>(q x,x))
  have MJ : Measurable (fun x=>(x,q x)) := measurable_id.prodMk hq
  have MK : Measurable (fun x=>(q x,x)) := hq.prodMk measurable_id
  have D {m : Measure (ℝ×ℝ)} : AEStronglyMeasurable (fun p : ℝ×ℝ=>(p.1-p.2)^2) m :=
    ((continuous_fst.sub continuous_snd).pow 2).aestronglyMeasurable
  have W (x : ℝ) : (q x-x)^2=(x-q x)^2 := by ring
  refine ⟨⟨J,isProbabilityMeasure_map MJ.aemeasurable,?_,?_,?_,?_⟩,
    ⟨K,isProbabilityMeasure_map MK.aemeasurable,?_,?_,?_,?_⟩⟩
  · rw [show J=μ.map (fun x=>(x,q x)) from rfl,Measure.map_map measurable_fst MJ]
    exact Measure.map_id
  · rw [show J=μ.map (fun x=>(x,q x)) from rfl,Measure.map_map measurable_snd MJ]
    rfl
  · exact (integrable_map_measure D MJ.aemeasurable).2 I
  · unfold prattCouplingCost J
    exact (integral_map MJ.aemeasurable D).symm
  · rw [show K=μ.map (fun x=>(q x,x)) from rfl,Measure.map_map measurable_fst MK]
    rfl
  · rw [show K=μ.map (fun x=>(q x,x)) from rfl,Measure.map_map measurable_snd MK]
    exact Measure.map_id
  · apply (integrable_map_measure D MK.aemeasurable).2
    change Integrable (fun x=>(q x-x)^2) μ
    simpa only [W] using I
  · unfold prattCouplingCost K
    rw [integral_map MK.aemeasurable D]
    simp only [W]

/-- Measurable rounding on a bounded mesh has transport error at most
mesh-width squared plus four times the squared tail of the source law. -/
theorem pratt_quantizer_squared_error (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (q : ℝ→ℝ) (hq : Measurable q) (R δ : ℝ) (hδ : 0≤δ)
    (range : ∀ x,|q x|≤R) (mesh : ∀ x,|x|≤R → |x-q x|≤δ)
    (H : Integrable (fun x : ℝ=>x^2) μ) :
    Integrable (fun x=>(x-q x)^2) μ ∧
      (∫ x,(x-q x)^2 ∂μ) ≤ δ^2+4*(∫ x in {x : ℝ | R < |x|},x^2 ∂μ) := by
  let T := {x : ℝ | R < |x|}
  have MT : MeasurableSet T := measurableSet_lt measurable_const continuous_abs.measurable
  let d (x : ℝ) := (x-q x)^2
  let f (x : ℝ) := δ^2+4*T.indicator (fun x=>x^2) x
  have D : AEStronglyMeasurable d μ := ((measurable_id.sub hq).pow_const 2).aestronglyMeasurable
  have F : Integrable f μ := (integrable_const _).add ((H.indicator MT).const_mul _)
  have N (x : ℝ) : d x≤f x := by
    by_cases h : x∈T
    · have h' : R < |x| := h
      have t : |x-q x|≤2*|x| := by
        calc
          _ ≤ |x|+|q x| := by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le x (-q x)
          _ ≤ _ := by linarith [range x]
      have t' := pow_le_pow_left₀ (abs_nonneg _) t 2
      rw [sq_abs,mul_pow,sq_abs] at t'
      unfold f d
      rw [indicator_of_mem h]
      nlinarith only [t',sq_nonneg δ]
    · have h' : |x|≤R := le_of_not_gt h
      have t := pow_le_pow_left₀ (abs_nonneg _) (mesh x h') 2
      rw [sq_abs] at t
      unfold f d
      rw [indicator_of_not_mem h,mul_zero,add_zero]
      exact t
  have D' : Integrable d μ := F.mono' D (Filter.Eventually.of_forall fun x=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (x-q x))]
    exact N x)
  refine ⟨D',?_⟩
  have C := integral_mono D' F N
  change (∫ x,d x ∂μ) ≤ _
  refine C.trans_eq ?_
  unfold f
  rw [integral_add (integrable_const _) ((H.indicator MT).const_mul _),integral_const_mul,
    integral_indicator MT]
  simp [T]

end
end Pratt

#print axioms Pratt.pratt_deterministic_quadratic_cost
#print axioms Pratt.pratt_quantizer_squared_error
