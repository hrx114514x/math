import Suite.PrattResumeLabelDepthGEMMarkedPrefixModel
import Suite.PrattResumeLabelDepthActualSoftTests
import Suite.PrattResumeLabelDepthGEMPrefixConditional
import Suite.PrattResumeLabelDepthFiniteAffineContraction
import Suite.PrattResumeLabelDepthSmoothLawDistance
namespace Pratt
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Classical BoundedContinuousFunction ENNReal
noncomputable section
set_option maxHeartbeats 2300000

def prattLabelFiniteGEMConditionalTest
    (κ : Kernel (Icc (0:ℝ) 1) ℝ) (n : ℕ) (F : ℝ→ᵇℝ) (v : Fin n→Icc (0:ℝ) 1) : ℝ :=
    ∫ z,F (prattLabelObservedMarkValue n (fun i=>(v i,z i)))
      ∂Measure.pi (fun i : Fin n=>κ (v i))

theorem pratt_label_finite_GEM_conditional_test_measurable
    (κ : Kernel (Icc (0:ℝ) 1) ℝ) [IsMarkovKernel κ] (n : ℕ) (F : ℝ→ᵇℝ) :
    StronglyMeasurable (prattLabelFiniteGEMConditionalTest κ n F) := by
  let K := prattLabelFiniteConditionalKernel (ι:=Fin n) κ
  let J (x : (Fin n→Icc (0:ℝ) 1)×(Fin n→ℝ)) (i : Fin n) := (x.1 i,x.2 i)
  have Jm : Measurable J := pratt_label_finite_mark_pairing_measurable n
  have hG : StronglyMeasurable (fun x => F (prattLabelObservedMarkValue n (J x))) :=
    ((F.continuous.comp (pratt_label_observed_mark_continuous n)).measurable.comp Jm).stronglyMeasurable
  exact hG.integral_kernel_prod_right' (κ := K)

theorem pratt_label_finite_GEM_conditional_test_bound
    (κ : Kernel (Icc (0:ℝ) 1) ℝ) [IsMarkovKernel κ] (n : ℕ) (F : ℝ→ᵇℝ)
    (v : Fin n→Icc (0:ℝ) 1) :
    ‖prattLabelFiniteGEMConditionalTest κ n F v‖ ≤ ‖F‖ := by
  unfold prattLabelFiniteGEMConditionalTest
  simpa only [Measure.real,measure_univ,ENNReal.toReal_one,mul_one] using
    (norm_integral_le_of_norm_le_const
      (μ := Measure.pi (fun i : Fin n=>κ (v i)))
      (f := fun z : Fin n→ℝ => F (prattLabelObservedMarkValue n (fun i=>(v i,z i))))
      (Eventually.of_forall (fun _=>F.norm_coe_le_norm _)))

theorem pratt_label_GEM_marked_half_test (ν : ProbabilityMeasure PrattMarkSpace)
    (M : ProbabilityMeasure ℝ) (iM : Integrable id (M : Measure ℝ))
    (fix : (prattGEMMarkedProduct (M : Measure ℝ)).map prattGEMValue = (M : Measure ℝ))
    (F : PrattBoundedSmoothTest) (a D : ℝ) (hD : 0≤D)
    (hFib : ∀ᵐ v ∂prattUnitUniform,∀ s w : ℝ,0≤w→
      |(∫ y,F.f (s+w*y) ∂prattLabelMarkedConditional ν v)-
        (∫ y,F.f (s+w*y) ∂(M:Measure ℝ))|≤w^2*D)
    (hA : Tendsto (fun n=>∫ x,prattSmoothBundled F (prattLabelObservedMarkValue n x)
      ∂prattLabelGEMMarkedFiniteLaw n ν) atTop (𝓝 a)) :
    |a-(∫ x,F.f x ∂(M:Measure ℝ))|≤D/2 := by
  let Fc := prattSmoothBundled F
  let κ := prattLabelClosedMarkedKernel ν
  let σ := Kernel.const (Icc (0:ℝ) 1) (M : Measure ℝ)
  let A (n : ℕ) (U : ℕ→ℝ) := prattLabelFiniteGEMConditionalTest κ n Fc (prattLabelGEMMassVector n U)
  let B (n : ℕ) (U : ℕ→ℝ) := prattLabelFiniteGEMConditionalTest σ n Fc (prattLabelGEMMassVector n U)
  have iT (τ : Kernel (Icc (0:ℝ) 1) ℝ) [IsMarkovKernel τ] (n : ℕ) :
      Integrable (fun U => prattLabelFiniteGEMConditionalTest τ n Fc (prattLabelGEMMassVector n U))
        prattWalkUniformProduct :=
    (integrable_const ‖Fc‖).mono'
      ((pratt_label_finite_GEM_conditional_test_measurable τ n Fc).measurable.comp
        (pratt_label_GEM_mass_vector_measurable n)).aestronglyMeasurable
      (Eventually.of_forall (fun U => pratt_label_finite_GEM_conditional_test_bound τ n Fc _))
  apply pratt_GEM_prefix_comparison_at_limit A B a _ D hD (iT κ) (iT σ)
  · intro n
    let raw (U : ℕ→ℝ) (i : Fin n) := prattLabelStickWeight U i.val
    have hr : Measurable raw := measurable_pi_lambda _ (fun i=>pratt_label_stick_weight_measurable i.val)
    have hAll : ∀ᵐ v ∂Measure.pi (fun _ : Fin n=>prattUnitUniform), ∀ i : Fin n,
        ∀ s w : ℝ,0≤w→|(∫ y,F.f (s+w*y) ∂prattLabelMarkedConditional ν (v i))-
        (∫ y,F.f (s+w*y) ∂(M:Measure ℝ))|≤w^2*D := by
      apply ae_all_iff.mpr
      intro i
      exact (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin n=>prattUnitUniform) (i:=i)).eventually hFib
    have hZ : ∀ᵐ v ∂prattWalkUniformProduct.map raw, ∀ i : Fin n,∀ s w : ℝ,0≤w→
        |(∫ y,F.f (s+w*y) ∂prattLabelMarkedConditional ν (v i))-
        (∫ y,F.f (s+w*y) ∂(M:Measure ℝ))|≤w^2*D := by
      rw [show prattWalkUniformProduct.map raw = _ from pratt_actual_stick_prefix_flat_density n]
      exact (withDensity_absolutelyContinuous _ _).ae_le hAll
    have hU := ae_of_ae_map hr.aemeasurable hZ
    filter_upwards [hU,pratt_label_GEM_mass_vector_exact n] with U hU hMass
    let v := prattLabelGEMMassVector n U
    let w (i : Fin n) := (v i).val
    let s := 1 + ∑ i,w i*Real.log (w i)
    have hFibre (i : Fin n) (b a : ℝ) (ha : 0≤a) :
      |(∫ y,F.f (b+a*y) ∂κ (v i))-(∫ y,F.f (b+a*y) ∂(M:Measure ℝ))|≤a^2*D := by
      have he : κ (v i) = prattLabelMarkedConditional ν (raw U i) := by
        change (prattLabelMarkedConditional ν).comap Subtype.val measurable_subtype_coe (v i) = _
        rw [Kernel.comap_apply,hMass i]
      rw [he]
      exact hU i b a ha
    have hF := pratt_label_finite_affine_conditionals_compare n (fun i => κ (v i))
      (fun _ => (M:Measure ℝ)) F s D w (fun i => (v i).property.1) hFibre
    have hh (z : Fin n→ℝ) : prattLabelObservedMarkValue n (fun i=>(v i,z i)) = s+∑ i,w i*z i := by
      unfold prattLabelObservedMarkValue s w
      simp_rw [mul_add,Finset.sum_add_distrib,add_assoc]
    unfold A B prattLabelFiniteGEMConditionalTest
    change |(∫ z,F.f (prattLabelObservedMarkValue n (fun i=>(v i,z i))) ∂Measure.pi (fun i=>κ (v i))) -
      (∫ z,F.f (prattLabelObservedMarkValue n (fun i=>(v i,z i))) ∂Measure.pi (fun _ : Fin n=>(M:Measure ℝ)))|≤_
    simp_rw [hh]
    rw [←Fin.sum_univ_eq_sum_range (fun j => prattLabelStickWeight U j ^ 2) n]
    simpa only [w,v,hMass] using hF
  · apply hA.congr'
    apply Eventually.of_forall
    intro n
    have hI := pratt_label_GEM_marked_finite_integral n ν (Fc.compContinuous ⟨prattLabelObservedMarkValue n, pratt_label_observed_mark_continuous n⟩)
    change (∫ x,Fc (prattLabelObservedMarkValue n x) ∂prattLabelGEMMarkedFiniteLaw n ν)=
      ∫ v,prattLabelFiniteGEMConditionalTest κ n Fc v ∂prattLabelGEMFiniteMassLaw n at hI
    rw [prattLabelGEMFiniteMassLaw,integral_map (pratt_label_GEM_mass_vector_measurable n).aemeasurable
      (pratt_label_finite_GEM_conditional_test_measurable κ n Fc).aestronglyMeasurable] at hI
    exact hI
  · apply (pratt_GEM_actual_fixed_law_prefix_test (M:Measure ℝ) iM fix Fc).congr'
    apply Eventually.of_forall
    intro n
    change (∫ x,Fc (prattGEMValuePrefix n x) ∂prattGEMMarkedProduct (M:Measure ℝ))=
      (∫ U,B n U ∂prattWalkUniformProduct)
    rw [pratt_label_GEM_prefix_conditional_finite (M:Measure ℝ) n Fc]
    apply integral_congr_ae
    filter_upwards [pratt_label_GEM_mass_vector_exact n] with U hU
    unfold B prattLabelFiniteGEMConditionalTest prattLabelObservedMarkValue
    change (∫ z,Fc (1 + ∑ i : Fin n,prattLabelStickWeight U i.val *
      (Real.log (prattLabelStickWeight U i.val) + z i)) ∂Measure.pi (fun _ : Fin n=>(M:Measure ℝ))) =
      ∫ z,Fc (1 + ∑ i : Fin n,(prattLabelGEMMassVector n U i).val *
        (Real.log (prattLabelGEMMassVector n U i).val + z i)) ∂Measure.pi (fun _ : Fin n=>(M:Measure ℝ))
    simp_rw [hU]

#print axioms pratt_label_GEM_marked_half_test
end
end Pratt
