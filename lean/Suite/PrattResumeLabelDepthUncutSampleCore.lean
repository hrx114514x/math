import Suite.PrattResumeLabelDepthActualSoftTests
import Suite.PrattResumeLabelDepthMarkedSimplexDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical BoundedContinuousFunction ENNReal
noncomputable section
set_option maxHeartbeats 2400000

def prattLabelUncutMarkedSamplingMean (B : ℕ → ℝ) (k : ℕ) (u : ℝ)
    (G : (Fin k → PrattMarkSpace) → ℝ) : ℝ :=
  let Q := prattLabelExpPrimeCut u
  (∑ p ∈ Q, ∑ f ∈ (prattPrimeTupleDistinct Q k).filter (fun f => ∀ i, (f i).val ∈ children p),
    prattLabelTupleSamplingWeight u f * G (fun i => (prattLabelMarkedLawPosition u (f i).val, B (f i).val))) /
    (Q.card : ℝ)

theorem pratt_label_soft_sampling_eq_uncut_gate (B : ℕ → ℝ) (k : ℕ) (δ u : ℝ)
    (hu : 0 < u) (hδ : 0 < δ) (G : (Fin k → PrattMarkSpace) →ᵇ ℝ) :
    prattLabelMarkedSamplingMean B k δ u (prattLabelSampleSoftGateBCF δ k * G) =
      prattLabelUncutMarkedSamplingMean B k u (prattLabelSampleSoftGateBCF δ k * G) := by
  unfold prattLabelMarkedSamplingMean prattLabelUncutMarkedSamplingMean
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro f hf
  let x : Fin k → PrattMarkSpace := fun i => (prattLabelMarkedLawPosition u (f i).val,B (f i).val)
  have hx (i : Fin k) : (x i).1.val = prattLabelTupleMass u f i :=
    pratt_label_marked_law_position_exact u hu (f i).property
  change prattLabelTupleCutWeight δ u (fun f => (prattLabelSampleSoftGateBCF δ k * G)
    (fun i => (prattLabelMarkedLawPosition u (f i).val,B (f i).val))) f =
      prattLabelTupleSamplingWeight u f * (prattLabelSampleSoftGateBCF δ k * G) x
  unfold prattLabelTupleCutWeight
  split_ifs with h
  · rfl
  · have h' : ¬prattLabelMarkedInterior k δ x := by
      unfold prattLabelMarkedInterior
      simpa only [hx] using h
    rw [pratt_label_soft_gate_BCF_test_support δ hδ k G x h', mul_zero]

theorem pratt_label_soft_integral_under_tilt (k : ℕ) (δ : ℝ) (hδ : 0<δ)
    (π : Measure (Fin k → PrattMarkSpace))
    (G : (Fin k → PrattMarkSpace) →ᵇ ℝ) :
    (∫ x, prattLabelMarkedInteriorTest k δ (prattLabelSampleSoftGateBCF δ k * G) x ∂π) =
      ∫ x, (prattLabelSampleSoftGateBCF δ k * G) x ∂π.withDensity
        (fun x => ENNReal.ofReal (prattLabelMarkedSimplexDensity k (fun i => (x i).1))) := by
  have hm : Measurable (fun x : Fin k → PrattMarkSpace =>
      ENNReal.ofReal (prattLabelMarkedSimplexDensity k (fun i => (x i).1))) :=
    ((pratt_label_marked_simplex_density_measurable k).comp
      (measurable_pi_iff.mpr (fun i => measurable_fst.comp (measurable_pi_apply i)))).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change _ = (ENNReal.ofReal (prattLabelMarkedSimplexDensity k (fun i => (x i).1))).toReal *
    (prattLabelSampleSoftGateBCF δ k * G) x
  rw [ENNReal.toReal_ofReal (pratt_label_marked_simplex_density_nonneg _ _)]
  by_cases hx : prattLabelMarkedInterior k δ x
  · have hx' : (∀ i : Fin k,0 < (x i).1.val) ∧ (∑ i,(x i).1.val)<1 :=
      ⟨fun i => hδ.trans_le (hx.1 i),hx.2.trans_lt (by linarith)⟩
    unfold prattLabelMarkedInteriorTest prattLabelMarkedSimplexDensity
    rw [if_pos (show (∀ i : Fin k,δ≤(x i).1.val) ∧ (∑ i,(x i).1.val)≤1-δ from hx),if_pos hx',mul_comm]
    rfl
  · unfold prattLabelMarkedInteriorTest
    rw [if_neg (show ¬((∀ i : Fin k,δ≤(x i).1.val) ∧ (∑ i,(x i).1.val)≤1-δ) from hx),pratt_label_soft_gate_BCF_test_support δ hδ k G x hx,mul_zero]

theorem pratt_label_soft_tests_tilt_exhaust (k : ℕ) (ρ : Measure (Fin k → PrattMarkSpace))
    [IsProbabilityMeasure ρ] (hρ : ∀ᵐ x ∂ρ, (∀ i, 0 < (x i).1.val) ∧ (∑ i, (x i).1.val)<1)
    (δ : ℕ → ℝ) (hδ : ∀ n,0<δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    (G : (Fin k → PrattMarkSpace) →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, (prattLabelSampleSoftGateBCF (δ n) k * G) x ∂ρ)
      atTop (𝓝 (∫ x,G x ∂ρ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖G‖)
  · intro n
    exact ((prattLabelSampleSoftGateBCF (δ n) k * G).continuous.measurable).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    apply Eventually.of_forall
    intro x
    change ‖prattLabelSampleSoftGate (δ n) k x * G x‖≤‖G‖
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (pratt_label_sample_soft_gate_range (δ n) k x).1,mul_comm]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pratt_label_sample_soft_gate_range (δ n) k x).2).trans
      (G.norm_coe_le_norm x)
  · filter_upwards [hρ] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [pratt_label_soft_gate_eventually_one k x hx δ hδ hδ0] with n hn
    change G x = prattLabelSampleSoftGate (δ n) k x * G x
    rw [hn,one_mul]


#print axioms pratt_label_soft_sampling_eq_uncut_gate
#print axioms pratt_label_soft_integral_under_tilt
#print axioms pratt_label_soft_tests_tilt_exhaust
end
end Pratt
