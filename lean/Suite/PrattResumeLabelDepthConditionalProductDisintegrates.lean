import Suite.PrattResumeLabelDepthFiniteConditionalKernel
import Suite.PrattResumeLabelDepthFiniteProductLIntegral
namespace Pratt
open Filter MeasureTheory Set Topology ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 2100000

/-- The true finite marked product is the mass product with conditionally
independent true kernel marks, regrouped coordinate by coordinate. -/
theorem pratt_label_finite_conditional_product_disintegrates {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ] (n : ℕ) :
    ((Measure.pi (fun _ : Fin n=>μ)).compProd
        (prattLabelFiniteConditionalKernel (ι:=Fin n) κ)).map
      (fun z : (Fin n→α)×(Fin n→β)=>fun i=>(z.1 i,z.2 i))=
      Measure.pi (fun _ : Fin n=>μ.compProd κ) := by
  let J (z : (Fin n→α)×(Fin n→β)) (i : Fin n) := (z.1 i,z.2 i)
  have hJ : Measurable J :=
    measurable_pi_iff.mpr (fun i=>((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))
  let K : Kernel (Fin n→α) (Fin n→β) := prattLabelFiniteConditionalKernel κ
  let μn := Measure.pi (fun _ : Fin n=>μ)
  symm
  apply Measure.pi_eq
  intro S hS
  have hp : MeasurableSet (Set.pi Set.univ S) :=
    MeasurableSet.pi Set.countable_univ (fun i _=>hS i)
  have hP : MeasurableSet (J ⁻¹' Set.pi Set.univ S) := hJ hp
  rw [Measure.map_apply hJ hp,Measure.compProd_apply hP]
  have he (x : Fin n→α) :
      Prod.mk x ⁻¹' (J ⁻¹' Set.pi Set.univ S)=
        Set.pi Set.univ (fun i=>Prod.mk (x i) ⁻¹' S i) := by
    ext y
    rfl
  change (∫⁻ x,K x (Prod.mk x ⁻¹' (J ⁻¹' Set.pi Set.univ S)) ∂μn)=_
  simp_rw [he,show ∀ x : Fin n→α,K x = Measure.pi (fun i=>κ (x i)) from fun x=>
    pratt_label_finite_conditional_kernel_eval κ x,Measure.pi_pi]
  have hM (i : Fin n) : Measurable (fun v=>κ v (Prod.mk v ⁻¹' S i)) :=
    Kernel.measurable_kernel_prodMk_left (hS i)
  rw [pratt_label_finite_product_lintegral μ n (fun i v=>κ v (Prod.mk v ⁻¹' S i)) hM]
  apply Finset.prod_congr rfl
  intro i _
  rw [Measure.compProd_apply (hS i)]

#print axioms pratt_label_finite_conditional_product_disintegrates
end
end Pratt
