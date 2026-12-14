import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Prod
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 1700000

theorem pratt_label_finite_product_lintegral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (k : ℕ) (f : Fin k→X→ℝ≥0∞)
    (hf : ∀ i,Measurable (f i)) :
    (∫⁻ a : Fin k→X,∏ i,f i (a i) ∂(Measure.pi (fun _ : Fin k=>μ)))=
      ∏ i,∫⁻ z,f i z ∂μ := by
  induction k with
  | zero => simp
  | succ k ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1)=>X) 0).symm
    have hm := (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1)=>μ) 0).symm
    have hη : ∫⁻ z : X×(Fin k→X),(∏ i,f i (e z i)) ∂(μ.prod (Measure.pi (fun _ : Fin k=>μ)))=
        ∫⁻ a : Fin (k+1)→X,∏ i,f i (a i) ∂(Measure.pi (fun _ : Fin (k+1)=>μ)) :=
      hm.lintegral_comp_emb e.measurableEmbedding (fun a : Fin (k+1)→X=>∏ i,f i (a i))
    rw [←hη,Fin.prod_univ_succ]
    have he (z : X×(Fin k→X)) : e z=Fin.cons z.1 z.2 := by
      simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNth_zero,Fin.consEquiv]
    simp_rw [he,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
    have hg : Measurable (fun z : Fin k→X=>∏ i : Fin k,f i.succ (z i)) :=
      Finset.measurable_prod (Finset.univ : Finset (Fin k)) (fun i _=>(hf i.succ).comp (measurable_pi_apply i))
    rw [lintegral_prod_mul (hf 0).aemeasurable hg.aemeasurable]
    exact congrArg (fun r=>(∫⁻ z,f 0 z ∂μ)*r) (ih (fun i=>f i.succ) (fun i=>hf i.succ))

#print axioms pratt_label_finite_product_lintegral
end
end Pratt
