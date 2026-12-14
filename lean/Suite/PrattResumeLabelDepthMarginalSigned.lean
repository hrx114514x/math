import Suite.PrattResumeLabelDepthMarginalMean
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1300000

theorem pratt_labels_depth_marginal_signed (H : PrattLabelsExternalH) (c : ℕ→ℝ)
    (hTc : ∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q)))
    (g : ℕ→ℝ) (hg : ∀ q,q.Prime→|g q|≤1) :
    Tendsto (fun x : ℝ =>
      (∑ p∈((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime),labelCost g p/Real.log (p:ℝ))/
          (((Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).card:ℝ)) atTop (𝓝 (∑' q,g q*c q)) := by
  have h := pratt_labels_depth_marginal_mean H c hTc g hg
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) ?_ h
  filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
  let P := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime
  let A (p : ℕ) := labelCost g p/Real.log (p:ℝ)
  let C := ∑' q,g q*c q
  have h₂ : 2∈P := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by norm_num,
    (Nat.le_floor_iff (by linarith)).mpr hx⟩,Nat.prime_two⟩
  have hN : 0<(P.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨2,h₂⟩
  change ‖(∑ p∈P,A p)/(P.card:ℝ)-C‖≤(∑ p∈P,|A p-C|)/(P.card:ℝ)
  have he : (∑ p∈P,A p)/(P.card:ℝ)-C=(∑ p∈P,(A p-C))/(P.card:ℝ) := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    field_simp [hN.ne']
    <;> ring
  rw [he,Real.norm_eq_abs,abs_div,abs_of_pos hN]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hN.le

#print axioms pratt_labels_depth_marginal_signed
end
end Pratt
