import Suite.PrattResumeLabelDepthClosedGEMMassLaw
import Suite.PrattResumeLabelDepthFlatStickDensity
import Suite.PrattResumeLabelDepthMapDensity
import Suite.PrattResumeLabelDepthMarkedSimplexDensity
namespace Pratt
open MeasureTheory Filter Set ProbabilityTheory
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1600000

theorem pratt_label_clamped_GEM_finite_density (k : ℕ) :
    prattLabelGEMFiniteMassLaw k =
      (Measure.pi (fun _ : Fin k => prattLabelUnitUniformSubtype)).withDensity
        (fun v => ENNReal.ofReal (prattLabelMarkedSimplexDensity k v)) := by
  let U := prattUnitUniform
  let V := prattLabelUnitUniformSubtype
  let c (x : Fin k → ℝ) (i : Fin k) := prattLabelClampUnit (x i)
  let w (z : ℕ → ℝ) (i : Fin k) := prattLabelStickWeight z i.val
  have hc : Measurable c := measurable_pi_lambda _ (fun i =>
    pratt_label_clamp_unit_measurable.comp (measurable_pi_apply i))
  have hw : Measurable w := measurable_pi_lambda _ (fun i =>
    pratt_label_stick_weight_measurable i.val)
  have hMap : (Measure.pi (fun _ : Fin k => U)).map c = Measure.pi (fun _ : Fin k => V) :=
    (measurePreserving_pi _ _ (fun _ : Fin k => ⟨pratt_label_clamp_unit_measurable,rfl⟩)).map_eq
  have hEqual : ∀ᵐ x ∂Measure.pi (fun _ : Fin k => U),
      prattLabelRealSimplexDensity k x = prattLabelMarkedSimplexDensity k (c x) := by
    have hMass (i : Fin k) : ∀ᵐ x ∂Measure.pi (fun _ : Fin k => U), (c x i).val=x i := by
      exact (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin k => U) (i:=i)).eventually pratt_label_uniform_ae_clamp_exact
    have hMass' : ∀ᵐ x ∂Measure.pi (fun _ : Fin k => U), ∀ i, (c x i).val=x i := ae_all_iff.mpr hMass
    filter_upwards [hMass'] with x hx
    unfold prattLabelRealSimplexDensity prattRealSimplexRaw prattSimplexBefore
      prattLabelMarkedSimplexDensity
    simp_rw [hx]
  change prattWalkUniformProduct.map (c ∘ w)=_
  rw [←Measure.map_map hc hw,show prattWalkUniformProduct.map w =
    (Measure.pi (fun _ : Fin k => U)).withDensity (fun v => ENNReal.ofReal (prattLabelRealSimplexDensity k v))
      from pratt_actual_stick_prefix_flat_density k]
  have hEq : (Measure.pi (fun _ : Fin k => U)).withDensity (fun v=>ENNReal.ofReal (prattLabelRealSimplexDensity k v)) =
      (Measure.pi (fun _ : Fin k => U)).withDensity (fun v=>ENNReal.ofReal (prattLabelMarkedSimplexDensity k (c v))) :=
    withDensity_congr_ae (hEqual.mono (fun _ h => congrArg ENNReal.ofReal h))
  rw [hEq,pratt_label_map_withDensity_pullback _ c hc _ (pratt_label_marked_simplex_density_measurable k).ennreal_ofReal,hMap]

#print axioms pratt_label_clamped_GEM_finite_density
end
end Pratt
