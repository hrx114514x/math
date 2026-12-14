import Suite.PrattResumeLabelRenewalMassL1

namespace Pratt
open Filter
open scoped BigOperators Classical Topology
noncomputable section

theorem pratt_label_mass_limit_from_l1 (a K : ℝ) (ha : 0<a) (c : ℕ→ℝ)
    (hL : ∀ u : ℝ,4≤u→Summable (fun q=>|prattLabelMass u q-c q|) ∧
      (∑' q,|prattLabelMass u q-c q|)≤K*u^(-a)) (q : ℕ) :
    Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q)) := by
  have hT : Tendsto (fun u : ℝ=>K*u^(-a)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop ha).const_mul K
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _=>norm_nonneg _)) _ hT
  filter_upwards [eventually_ge_atTop (4:ℝ)] with u hu
  rw [Real.norm_eq_abs]
  have HS := (hL u hu).1.sum_le_tsum {q} (fun _ _=>abs_nonneg _)
  exact (by simpa only [Finset.sum_singleton] using HS :
    |prattLabelMass u q-c q|≤∑' r,|prattLabelMass u r-c r|).trans (hL u hu).2

#print axioms pratt_label_mass_limit_from_l1
end
end Pratt
