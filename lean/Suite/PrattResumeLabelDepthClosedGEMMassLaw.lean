import Suite.PrattResumeLabelDepthClosedSupportTransport
import Suite.PrattResumeLabelDepthStickMassLaw
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
namespace Pratt
open Filter MeasureTheory Set ProbabilityTheory Topology
open scoped Classical BoundedContinuousFunction ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 1200000

def prattLabelGEMMassVector (k : ℕ) (U : ℕ → ℝ) : Fin k → Icc (0:ℝ) 1 :=
  fun i => prattLabelClampUnit (prattLabelStickWeight U i.val)

theorem pratt_label_GEM_mass_vector_measurable (k : ℕ) :
    Measurable (prattLabelGEMMassVector k) :=
  measurable_pi_iff.mpr (fun i =>
    pratt_label_clamp_unit_measurable.comp (pratt_label_stick_weight_measurable i.val))

def prattLabelGEMFiniteMassLaw (k : ℕ) : Measure (Fin k → Icc (0:ℝ) 1) :=
  prattWalkUniformProduct.map (prattLabelGEMMassVector k)

instance (k : ℕ) : IsProbabilityMeasure (prattLabelGEMFiniteMassLaw k) :=
  isProbabilityMeasure_map (pratt_label_GEM_mass_vector_measurable k).aemeasurable

theorem pratt_label_GEM_mass_vector_exact (k : ℕ) :
    ∀ᵐ U ∂prattWalkUniformProduct, ∀ i : Fin k,
      (prattLabelGEMMassVector k U i).val = prattLabelStickWeight U i.val := by
  filter_upwards [pratt_walk_uniform_ae] with U hU
  intro i
  obtain ⟨hi,hj⟩ := (pratt_label_stick_finite_mass U hU i.val).2.1
  exact congrArg Subtype.val (pratt_label_clamp_unit_exact ⟨_,hi.le,hj.le⟩)

theorem pratt_label_GEM_mass_vector_open_simplex (k : ℕ) :
    ∀ᵐ v ∂prattLabelGEMFiniteMassLaw k, (∀ i,0 < (v i).val) ∧ (∑ i,(v i).val)<1 := by
  have hv (i : Fin k) : Measurable (fun v : Fin k → Icc (0:ℝ) 1 => (v i).val) :=
    measurable_subtype_coe.comp (measurable_pi_apply i)
  have hs : MeasurableSet {v : Fin k → Icc (0:ℝ) 1 | (∀ i,0 < (v i).val) ∧ (∑ i,(v i).val)<1} := by
    have h₁ : MeasurableSet {v : Fin k → Icc (0:ℝ) 1 | ∀ i,0 < (v i).val} := by
      have he : {v : Fin k → Icc (0:ℝ) 1 | ∀ i,0 < (v i).val} =
          ⋂ i, {v | 0 < (v i).val} := by ext v; simp
      rw [he]
      exact MeasurableSet.iInter (fun i => measurableSet_lt measurable_const (hv i))
    exact h₁.inter (measurableSet_lt (Finset.measurable_sum _ (fun i _ => hv i)) measurable_const)
  rw [prattLabelGEMFiniteMassLaw, ae_map_iff (pratt_label_GEM_mass_vector_measurable k).aemeasurable hs]
  filter_upwards [pratt_walk_uniform_ae,pratt_label_GEM_mass_vector_exact k] with U hu he
  constructor
  · intro i
    rw [he]
    exact (pratt_label_stick_finite_mass U hu i.val).2.1.1
  · simp_rw [he]
    rw [Fin.sum_univ_eq_sum_range]
    exact (pratt_label_stick_finite_mass U hu k).2.2

theorem pratt_label_GEM_mass_expected_residual (k : ℕ) :
    (∫ v, (1-∑ i,(v i).val) ∂prattLabelGEMFiniteMassLaw k)=(1/2:ℝ)^k := by
  unfold prattLabelGEMFiniteMassLaw
  have hM : Measurable (fun v : Fin k → Icc (0:ℝ) 1 => 1-∑ i,(v i).val) :=
    measurable_const.sub (Finset.measurable_sum _ (fun i _=>measurable_subtype_coe.comp (measurable_pi_apply i)))
  rw [integral_map (pratt_label_GEM_mass_vector_measurable k).aemeasurable hM.aestronglyMeasurable]
  refine (integral_congr_ae (g:=fun U => prattLabelStickResidual U k) ?_).trans ?_
  · filter_upwards [pratt_label_GEM_mass_vector_exact k] with U hU
    simp_rw [hU]
    rw [Fin.sum_univ_eq_sum_range]
    linarith only [pratt_label_stick_telescopes U k]
  · have H := (pratt_label_stick_moments k 1).1
    norm_num at H
    exact H

#print axioms pratt_label_GEM_mass_vector_open_simplex
#print axioms pratt_label_GEM_mass_expected_residual
end
end Pratt
