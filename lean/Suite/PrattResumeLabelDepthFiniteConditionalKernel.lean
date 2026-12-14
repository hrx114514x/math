import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.MeasureTheory.Constructions.Pi
namespace Pratt
open Filter MeasureTheory Set Topology ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 1800000

variable {ι α β : Type*} [Fintype ι] [MeasurableSpace α] [MeasurableSpace β]

/-- For each vector of masses, the product of its actual conditional
Markov laws. No assumed parameter measurability of products. -/
def prattLabelFiniteConditionalKernel (κ : Kernel α β) [IsMarkovKernel κ] :
    Kernel (ι→α) (ι→β) where
  toFun z := Measure.pi (fun i=>κ (z i))
  measurable' := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_pi.symm
      isPiSystem_pi
    rintro _ ⟨T,hT,rfl⟩
    simp only [Set.mem_univ_pi] at hT
    simp_rw [Measure.pi_pi]
    exact Finset.measurable_prod _ (fun i _=> (Kernel.measurable_coe κ (hT i)).comp
      (measurable_pi_apply i))

theorem pratt_label_finite_conditional_kernel_eval (κ : Kernel α β) [IsMarkovKernel κ] (z : ι→α) :
    (prattLabelFiniteConditionalKernel κ) z=Measure.pi (fun i=>κ (z i)) := rfl

instance (κ : Kernel α β) [IsMarkovKernel κ] :
    IsMarkovKernel (prattLabelFiniteConditionalKernel (ι:=ι) κ) :=
  ⟨fun _=>by rw [pratt_label_finite_conditional_kernel_eval]; infer_instance⟩

#print axioms pratt_label_finite_conditional_kernel_eval
end
end Pratt
