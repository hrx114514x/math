import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
namespace Pratt
open Filter MeasureTheory Set
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1500000

theorem pratt_label_measure_pi_map_coordinates {ι X Y : Type*}
    [Fintype ι] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ι→Measure X) [∀ i, IsFiniteMeasure (μ i)]
    (f : X→Y) (hf : Measurable f) :
    (Measure.pi μ).map (fun z i=>f (z i))=Measure.pi (fun i=>(μ i).map f) := by
  symm
  apply Measure.pi_eq
  intro S hS
  have hF : Measurable (fun z : ι→X=>fun i=>f (z i)) :=
    measurable_pi_iff.mpr (fun i=>hf.comp (measurable_pi_apply i))
  rw [Measure.map_apply hF (MeasurableSet.pi Set.countable_univ (fun i _=>hS i))]
  have hE : (fun z : ι→X=>fun i=>f (z i)) ⁻¹' Set.pi Set.univ S=
      Set.pi Set.univ (fun i=>f ⁻¹' S i) := by
    ext z
    simp only [Set.mem_preimage,Set.mem_univ_pi]
  rw [hE,Measure.pi_pi]
  exact Finset.prod_congr rfl (fun i _=>(Measure.map_apply hf (hS i)).symm)

#print axioms pratt_label_measure_pi_map_coordinates
end
end Pratt
