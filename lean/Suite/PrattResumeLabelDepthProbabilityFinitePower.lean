import Suite.PrattResumeLabelDepthProbabilityProducts
import Mathlib.MeasureTheory.Constructions.Pi
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

def prattLabelProbabilityPower (μ : ProbabilityMeasure X) (n : ℕ) :
    ProbabilityMeasure (Fin n→X) :=
  ⟨Measure.pi (fun _ : Fin n=>μ.toMeasure),inferInstance⟩

theorem pratt_label_probability_power_succ (μ : ProbabilityMeasure X) (n : ℕ) :
    prattLabelProbabilityPower μ (n+1)=
      (μ.prod (prattLabelProbabilityPower μ n)).map
        (show Measurable (fun z : X×(Fin n→X)=>Fin.cons z.1 z.2) by
          exact measurable_pi_iff.mpr (fun i=>Fin.cases
            (by simpa only [Fin.cons_zero] using measurable_fst)
            (fun j=>by simpa only [Fin.cons_succ] using (measurable_pi_apply j).comp measurable_snd) i)
        ).aemeasurable := by
  apply ProbabilityMeasure.toMeasure_injective
  change (Measure.pi (fun _ : Fin (n+1)=>μ.toMeasure))=
    (μ.toMeasure.prod (Measure.pi (fun _ : Fin n=>μ.toMeasure))).map (fun z=>Fin.cons z.1 z.2)
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1)=>μ.toMeasure) 0).symm
  refine h.map_eq.symm.trans ?_
  congr 1
  funext z
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNth_zero,Fin.consEquiv]

theorem pratt_label_probability_finite_power_tendsto {I : Type*} {l : Filter I}
    {μ : I→ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (h : Tendsto μ l (𝓝 ν)) (n : ℕ) :
    Tendsto (fun i=>prattLabelProbabilityPower (μ i) n) l (𝓝 (prattLabelProbabilityPower ν n)) := by
  induction n with
  | zero =>
    have hEq (σ : ProbabilityMeasure X) :
        prattLabelProbabilityPower σ 0=prattLabelProbabilityPower ν 0 := by
      apply ProbabilityMeasure.toMeasure_injective
      change (Measure.pi (fun _ : Fin 0=>σ.toMeasure))=
        Measure.pi (fun _ : Fin 0=>ν.toMeasure)
      rw [Measure.pi_of_empty,Measure.pi_of_empty]
    simpa only [hEq] using (tendsto_const_nhds : Tendsto
      (fun _ : I=>prattLabelProbabilityPower ν 0) l (𝓝 (prattLabelProbabilityPower ν 0)))
  | succ n ih =>
    simp_rw [pratt_label_probability_power_succ]
    have hF : Continuous (fun z : X×(Fin n→X)=>(Fin.cons z.1 z.2 : Fin (n+1)→X)) := by
      apply continuous_pi
      intro i
      refine Fin.cases (motive := fun j : Fin (n+1) =>
        Continuous (fun z : X×(Fin n→X)=>(Fin.cons z.1 z.2 : Fin (n+1)→X) j)) ?_ (fun j=>?_) i
      · simp only [Fin.cons_zero]
        exact continuous_fst
      · simp only [Fin.cons_succ]
        exact (continuous_apply j).comp continuous_snd
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (pratt_label_probability_product_tendsto h ih) hF

#print axioms pratt_label_probability_finite_power_tendsto
end
end Pratt
