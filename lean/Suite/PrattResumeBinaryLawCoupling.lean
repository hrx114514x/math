import Suite.PrattResumeBinaryModelContraction
import Mathlib.MeasureTheory.Function.L2Space
namespace Pratt
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1300000

def prattModelT {Ω : Type*} (f : Ω→ℝ) :=
  prattBinaryStep prattBinaryToll id (fun u=>1-u) f

theorem prattModelT_measurable {Ω : Type*} [MeasurableSpace Ω] {f : Ω→ℝ}
    (hf : Measurable f) : Measurable (prattModelT f) := by
  have b := pratt_binary_toll_continuous.measurable
  unfold prattModelT prattBinaryStep
  fun_prop

def prattBinaryLawStep (ν : Measure ℝ) : Measure ℝ :=
  (prattBinaryUnitUniform.prod (ν.prod ν)).map (prattModelT id)

def prattBinaryCoupleStep (η : Measure (ℝ×ℝ)) : Measure (ℝ×ℝ) :=
  (prattBinaryUnitUniform.prod (η.prod η)).map (fun x=>(prattModelT Prod.fst x,prattModelT Prod.snd x))

instance (η : Measure (ℝ×ℝ)) [IsProbabilityMeasure η] :
    IsProbabilityMeasure (prattBinaryCoupleStep η) :=
  isProbabilityMeasure_map ((prattModelT_measurable measurable_fst).prodMk
    (prattModelT_measurable measurable_snd)).aemeasurable

theorem pratt_law_pushforward {Ω : Type*} [MeasurableSpace Ω]
    (η : Measure Ω) [IsProbabilityMeasure η] (f : Ω→ℝ) (hf : Measurable f) :
    (prattBinaryUnitUniform.prod (η.prod η)).map (prattModelT f) =
      prattBinaryLawStep (η.map f) := by
  unfold prattBinaryLawStep
  have hh := Measure.map_prod_map prattBinaryUnitUniform (η.prod η) measurable_id (hf.prodMap hf)
  rw [Measure.map_id] at hh
  rw [Measure.map_prod_map η η hf hf,hh, Measure.map_map (prattModelT_measurable measurable_id)
    (measurable_id.prodMap (hf.prodMap hf))]
  rfl

theorem pratt_binary_couple_first (η : Measure (ℝ×ℝ)) [IsProbabilityMeasure η] :
    (prattBinaryCoupleStep η).map Prod.fst = prattBinaryLawStep (η.map Prod.fst) := by
  unfold prattBinaryCoupleStep
  rw [Measure.map_map measurable_fst ((prattModelT_measurable measurable_fst).prodMk
    (prattModelT_measurable measurable_snd))]
  exact pratt_law_pushforward η Prod.fst measurable_fst

theorem pratt_binary_couple_second (η : Measure (ℝ×ℝ)) [IsProbabilityMeasure η] :
    (prattBinaryCoupleStep η).map Prod.snd = prattBinaryLawStep (η.map Prod.snd) := by
  unfold prattBinaryCoupleStep
  rw [Measure.map_map measurable_snd ((prattModelT_measurable measurable_fst).prodMk
    (prattModelT_measurable measurable_snd))]
  exact pratt_law_pushforward η Prod.snd measurable_snd

def PrattCenteredLaw (ν : Measure ℝ) : Prop :=
  Integrable id ν ∧ Integrable (fun x : ℝ=>x^2) ν ∧ (∫ x : ℝ,x ∂ν)=0

def prattCouplingCost (η : Measure (ℝ×ℝ)) : ℝ :=
  ∫ x,(x.1-x.2)^2 ∂η

theorem pratt_centered_coupling_integrable (η : Measure (ℝ×ℝ))
    (h1 : PrattCenteredLaw (η.map Prod.fst)) (h2 : PrattCenteredLaw (η.map Prod.snd)) :
    Integrable (fun x=>x.1-x.2) η ∧ Integrable (fun x=>(x.1-x.2)^2) η ∧
      (∫ x,x.1-x.2 ∂η)=0 := by
  have i1 : Integrable Prod.fst η := h1.1.comp_measurable measurable_fst
  have i2 : Integrable Prod.snd η := h2.1.comp_measurable measurable_snd
  have q1 : Integrable (fun x : ℝ×ℝ=>x.1^2) η := h1.2.1.comp_measurable measurable_fst
  have q2 : Integrable (fun x : ℝ×ℝ=>x.2^2) η := h2.2.1.comp_measurable measurable_snd
  have hc1 : (∫ x,x.1 ∂η)=0 :=
    (integral_map measurable_fst.aemeasurable stronglyMeasurable_id.aestronglyMeasurable).symm.trans h1.2.2
  have hc2 : (∫ x,x.2 ∂η)=0 :=
    (integral_map measurable_snd.aemeasurable stronglyMeasurable_id.aestronglyMeasurable).symm.trans h2.2.2
  refine ⟨i1.sub i2,?_,?_⟩
  · apply ((q1.add q2).const_mul 2).mono'
    · exact (((measurable_fst.sub measurable_snd).pow_const 2)).aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      change (x.1-x.2)^2 ≤ 2*(x.1^2+x.2^2)
      nlinarith [sq_nonneg (x.1+x.2)]
  · rw [integral_sub i1 i2,hc1,hc2,sub_zero]

theorem pratt_coupled_step_contracts_cost (η : Measure (ℝ×ℝ)) [IsProbabilityMeasure η]
    (h1 : PrattCenteredLaw (η.map Prod.fst)) (h2 : PrattCenteredLaw (η.map Prod.snd)) :
    prattCouplingCost (prattBinaryCoupleStep η)=(2/3)*prattCouplingCost η := by
  obtain ⟨h,hq,hc⟩ := pratt_centered_coupling_integrable η h1 h2
  unfold prattCouplingCost prattBinaryCoupleStep
  rw [integral_map ((prattModelT_measurable measurable_fst).prodMk
    (prattModelT_measurable measurable_snd)).aemeasurable
    ((measurable_fst.sub measurable_snd).pow_const 2).aestronglyMeasurable]
  exact pratt_binary_exact_squared_coupling η Prod.fst Prod.snd prattBinaryToll h hq hc

#print axioms pratt_coupled_step_contracts_cost
end
end Pratt
