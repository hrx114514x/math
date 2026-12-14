import Suite.PrattResumeEarlyLongRowOne
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace Pratt
open scoped BigOperators
noncomputable section

/-- Infinite version of the actual P long-link row, obtained from finite
cutoffs and nonnegativity. No interchange with another infinite sum. -/
theorem pratt_early_long_row_one_tsum (P : PrattProgressionP) (σ ε D : ℝ)
    (hσ : 0<σ) (hε : 0<ε) (hD : 0<D) :
    ∃ C : ℝ, 0≤C ∧ ∃ Q₀ : ℕ, ∀ Q≥Q₀,
    ∃ E : Finset ℕ, (E.card:ℝ)≤C*(Q:ℝ)/(Real.log Q)^D ∧
    ∀ q, q.Prime → Q<q → q≤2*Q → q∉E →
      let F := fun m : ℕ => if (m*q+1).Prime ∧ (Real.log (q:ℝ))^(3/4:ℝ)≤Real.log (m:ℝ)
        then prattEarlyWeightRatio σ q (m*q+1) else 0
      Summable F ∧ (∑' m : ℕ,F m)≤1/σ+ε := by
  classical
  obtain ⟨C,hC,Q₀,H⟩ := pratt_early_long_row_one P σ ε D hσ hε hD
  refine ⟨C,hC,Q₀,?_⟩
  intro Q hQ
  obtain ⟨E,hE,G⟩ := H Q hQ
  refine ⟨E,hE,?_⟩
  intro q hq hqQ hq2 hNot
  let good := fun m : ℕ => (m*q+1).Prime ∧ (Real.log (q:ℝ))^(3/4:ℝ)≤Real.log (m:ℝ)
  let F := fun m : ℕ => if good m then prattEarlyWeightRatio σ q (m*q+1) else 0
  change Summable F ∧ _
  have h0 (m:ℕ) : 0≤F m := by
    unfold F
    split_ifs with hh
    · exact div_nonneg (pratt_early_row_weight_nonneg σ _ (by exact_mod_cast hh.1.one_lt))
        (pratt_early_row_weight_nonneg σ _ (by exact_mod_cast hq.one_lt))
    · rfl
  have hB (N : ℕ) : (∑ m ∈ Finset.range N,F m)≤1/σ+ε := by
    unfold F
    rw [← Finset.sum_filter]
    exact G q hq hqQ hq2 hNot _ (fun m hm=>(Finset.mem_filter.mp hm).2)
  have hS := summable_of_sum_range_le h0 hB
  exact ⟨hS,hS.tsum_le_of_sum_range_le hB⟩

#print axioms pratt_early_long_row_one_tsum
end
end Pratt
