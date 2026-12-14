import Suite.PrattV14LabelCost

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2000000

def prattLabelTest (q : ℕ) (p : ℕ) : ℝ := if p=q then 1 else 0

theorem pratt_label_test_normalized (q p : ℕ) : |prattLabelTest q p|≤1 := by
  unfold prattLabelTest
  split <;> norm_num

theorem pratt_label_indicator_cost_nonneg (q p : ℕ) : 0≤labelCost (prattLabelTest q) p := by
  induction p using Nat.strong_induction_on with
  | h p IH =>
    have h0 : 0≤prattLabelTest q p := by unfold prattLabelTest; split <;> norm_num
    by_cases hp : p≤2
    · rwa [labelCost,if_pos hp]
    · rw [labelCost_step _ (lt_of_not_ge hp)]
      exact add_nonneg h0 (Finset.sum_nonneg (fun r hr=>IH r (child_lt hr)))

theorem pratt_label_indicator_cost_vanish (q p : ℕ) (hp : p.Prime) (hqp : p<q ∨ ¬q.Prime) :
    labelCost (prattLabelTest q) p=0 := by
  induction p using Nat.strong_induction_on with
  | h p IH =>
    have hne : p≠q := by
      rcases hqp with h | h
      · exact h.ne
      · exact fun H=>h (H ▸ hp)
    have h0 : prattLabelTest q p=0 := if_neg hne
    by_cases hLeaf : p≤2
    · rwa [labelCost,if_pos hLeaf]
    · rw [labelCost_step _ (lt_of_not_ge hLeaf),h0,zero_add]
      apply Finset.sum_eq_zero
      intro r hr
      exact IH r (child_lt hr) (child_prime hr) (hqp.imp ((child_lt hr).trans) id)

/-- Exact finite-coordinate expansion of the literal source statistic,
with a free cutoff ≥ root prime; no undischarged distribution premise. -/
theorem pratt_label_cost_finite_expansion (g : ℕ→ℝ) (N p : ℕ) (hp : p.Prime) (hpN : p≤N) :
    labelCost g p=∑ q∈(Finset.Icc 1 N).filter Nat.Prime,g q*labelCost (prattLabelTest q) p := by
  let P := (Finset.Icc 1 N).filter Nat.Prime
  have hRoot (r : ℕ) (hr : r.Prime) (hrN : r≤N) : (∑ q∈P,g q*prattLabelTest q r)=g r := by
    have hPr : r∈P := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr.pos,hrN⟩,hr⟩
    rw [Finset.sum_eq_single_of_mem r hPr]
    · simp [prattLabelTest]
    · intro q hq hneq
      rw [prattLabelTest,if_neg hneq.symm,mul_zero]
  change labelCost g p=∑ q∈P,g q*labelCost (prattLabelTest q) p
  induction p using Nat.strong_induction_on with
  | h p IH =>
    by_cases hLeaf : p≤2
    · rw [labelCost,if_pos hLeaf,←hRoot p hp hpN]
      exact Finset.sum_congr rfl (fun q _=>by rw [labelCost,if_pos hLeaf])
    · rw [labelCost_step g (lt_of_not_ge hLeaf),←hRoot p hp hpN]
      have H (q : ℕ) : labelCost (prattLabelTest q) p=prattLabelTest q p+
          ∑ r∈children p,labelCost (prattLabelTest q) r :=
        labelCost_step _ (lt_of_not_ge hLeaf)
      simp_rw [H]
      rw [show (∑ q∈P,g q*(prattLabelTest q p+∑ r∈children p,labelCost (prattLabelTest q) r))=
        (∑ q∈P,g q*prattLabelTest q p)+
          ∑ r∈children p,∑ q∈P,g q*labelCost (prattLabelTest q) r by
        simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
        rw [Finset.sum_comm (s:=P) (t:=children p)]]
      congr 1
      exact Finset.sum_congr rfl (fun r hr=>IH r (child_lt hr) (child_prime hr)
        ((child_lt hr).le.trans hpN))

#print axioms pratt_label_cost_finite_expansion
end
end Pratt
