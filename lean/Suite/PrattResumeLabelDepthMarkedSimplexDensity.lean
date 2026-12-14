import Suite.PrattResumeLabelDepthSamplingSoftLimit
namespace Pratt
open MeasureTheory Set
open scoped Classical
noncomputable section
def prattLabelMarkedSimplexDensity (k : ℕ) (v : Fin k → Icc (0:ℝ) 1) : ℝ :=
  if (∀ i, 0 < (v i).val) ∧ (∑ i, (v i).val) < 1 then
    ∏ i, (1 - ∑ j ∈ (Finset.univ.filter (fun j : Fin k => j < i)), (v j).val)⁻¹
  else 0

theorem pratt_label_marked_simplex_density_nonneg (k : ℕ) (v : Fin k → Icc (0:ℝ) 1) :
    0 ≤ prattLabelMarkedSimplexDensity k v := by
  unfold prattLabelMarkedSimplexDensity
  split_ifs with h
  · apply Finset.prod_nonneg
    intro i _
    have hi : (∑ j ∈ (Finset.univ.filter (fun j : Fin k => j < i)), (v j).val) ≤ ∑ j, (v j).val :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ => (v j).property.1)
    exact inv_nonneg.mpr (sub_nonneg.mpr (hi.trans h.2.le))
  · rfl

theorem pratt_label_marked_simplex_density_measurable (k : ℕ) :
    Measurable (prattLabelMarkedSimplexDensity k) := by
  have hv (i : Fin k) : Measurable (fun v : Fin k → Icc (0:ℝ) 1 => (v i).val) :=
    measurable_subtype_coe.comp (measurable_pi_apply i)
  have hs : MeasurableSet {v : Fin k → Icc (0:ℝ) 1 | (∀ i, 0 < (v i).val) ∧ (∑ i,(v i).val) < 1} := by
    have h₁ : MeasurableSet {v : Fin k → Icc (0:ℝ) 1 | ∀ i, 0 < (v i).val} := by
      have he : {v : Fin k → Icc (0:ℝ) 1 | ∀ i, 0 < (v i).val} = ⋂ i, {v | 0 < (v i).val} := by ext v; simp
      rw [he]
      exact MeasurableSet.iInter (fun i => measurableSet_lt measurable_const (hv i))
    exact h₁.inter (measurableSet_lt (Finset.measurable_sum _ (fun i _ => hv i)) measurable_const)
  exact Measurable.ite hs (Finset.measurable_prod _ (fun i _ =>
    (measurable_const.sub (Finset.measurable_sum _ (fun j _ => hv j))).inv)) measurable_const


#print axioms pratt_label_marked_simplex_density_measurable
end
end Pratt
