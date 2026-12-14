import Suite.PrattResumeGEMFiniteExpectationLimit
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
namespace Pratt
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped Classical BoundedContinuousFunction ENNReal
noncomputable section
set_option maxHeartbeats 1800000

theorem pratt_label_IID_finite_prefix {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (k : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => μ)).map (fun z : ℕ→X => fun i : Fin k => z i.val) =
      Measure.pi (fun _ : Fin k => μ) := by
  symm
  apply Measure.pi_eq
  intro S hS
  have he : Measurable (fun z : ℕ→X => fun i : Fin k => z i.val) :=
    measurable_pi_lambda _ (fun i=>measurable_pi_apply i.val)
  rw [Measure.map_apply he (MeasurableSet.univ_pi hS)]
  let t : ℕ → Set X := fun i => if h : i<k then S ⟨i,h⟩ else Set.univ
  have hT (i : ℕ) (hi : i ∈ Finset.range k) : MeasurableSet (t i) := by
    simpa [t,Finset.mem_range.mp hi] using hS ⟨i,Finset.mem_range.mp hi⟩
  have E : (fun z : ℕ→X => fun i : Fin k => z i.val) ⁻¹' (Set.pi Set.univ S) =
      Set.pi (↑(Finset.range k) : Set ℕ) t := by
    ext z
    simp only [Set.mem_preimage,Set.mem_univ_pi,Set.mem_pi,Finset.mem_coe]
    constructor
    · intro H i hi
      simpa [t,Finset.mem_range.mp hi] using H ⟨i,Finset.mem_range.mp hi⟩
    · intro H i
      simpa [t,i.isLt] using H i.val (Finset.mem_range.mpr i.isLt)
  rw [E,Measure.infinitePi_pi _ hT,←Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl (fun i _=>by simp [t,i.isLt])

theorem pratt_label_GEM_prefix_conditional_finite (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (k : ℕ) (F : ℝ→ᵇℝ) :
    (∫ x,F (prattGEMValuePrefix k x) ∂prattGEMMarkedProduct μ) =
      ∫ U, (∫ z,F (1 + ∑ i : Fin k,
        prattLabelStickWeight U i.val * (Real.log (prattLabelStickWeight U i.val) + z i))
          ∂Measure.pi (fun _ : Fin k => μ)) ∂prattWalkUniformProduct := by
  let Y := Measure.infinitePi (fun _ : ℕ => μ)
  have hY : prattGEMMarkedProduct μ = prattWalkUniformProduct.prod Y := rfl
  letI : IsProbabilityMeasure (prattGEMMarkedProduct μ) := by rw [hY]; infer_instance
  have hG : Integrable (fun x => F (prattGEMValuePrefix k x)) (prattGEMMarkedProduct μ) :=
    (integrable_const ‖F‖).mono' (F.continuous.measurable.comp
      (pratt_GEM_value_prefix_measurable k)).aestronglyMeasurable
      (Eventually.of_forall fun _ => F.norm_coe_le_norm _)
  rw [hY,integral_prod _ (hY ▸ hG)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro U
  let hel (z : ℕ→ℝ) (i : Fin k) := z i.val
  have hm : Measurable hel := measurable_pi_lambda _ (fun i=>measurable_pi_apply i.val)
  have hmF : Measurable (fun z : Fin k→ℝ => F (1+∑ i : Fin k,
      prattLabelStickWeight U i.val*(Real.log (prattLabelStickWeight U i.val)+z i))) := by
    apply F.continuous.measurable.comp
    exact measurable_const.add (Finset.measurable_sum _ (fun i _=>
      measurable_const.mul (measurable_const.add (measurable_pi_apply i))))
  have hmap : Y.map hel = Measure.pi (fun _ : Fin k => μ) := pratt_label_IID_finite_prefix μ k
  let T (z : Fin k→ℝ) := F (1+∑ i : Fin k,
      prattLabelStickWeight U i.val*(Real.log (prattLabelStickWeight U i.val)+z i))
  change (∫ z,F (prattGEMValuePrefix k (U,z)) ∂Y) = ∫ z,T z ∂Measure.pi (fun _ : Fin k=>μ)
  rw [←hmap,integral_map hm.aemeasurable (show AEStronglyMeasurable T (Y.map hel) from hmF.aestronglyMeasurable)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  congr 1
  unfold prattGEMValuePrefix binaryTollLog T hel
  simp only [mul_add,Finset.sum_add_distrib,add_assoc]
  rw [←Fin.sum_univ_eq_sum_range (fun i=>prattLabelStickWeight U i*Real.log (prattLabelStickWeight U i)) k,
    ←Fin.sum_univ_eq_sum_range (fun i=>prattLabelStickWeight U i*z i) k]

#print axioms pratt_label_GEM_prefix_conditional_finite
end
end Pratt
