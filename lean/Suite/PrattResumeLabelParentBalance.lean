import Suite.PrattResumeLabelRenewalFiniteMeasure

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1900000

def prattLabelImmediateParentTest (q p : ℕ) : ℝ :=
  if q∈children p then 1 else 0

theorem pratt_label_parent_test_normalized (q p : ℕ) : |prattLabelImmediateParentTest q p|≤1 := by
  unfold prattLabelImmediateParentTest
  split <;> norm_num

theorem pratt_label_parent_test_eq (q p : ℕ) :
    prattLabelImmediateParentTest q p=∑ r∈children p,prattLabelTest q r := by
  unfold prattLabelImmediateParentTest prattLabelTest
  by_cases h : q∈children p
  · rw [if_pos h,Finset.sum_eq_single_of_mem q h]
    · simp
    · intro r _ hr
      rw [if_neg hr]
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro r hr
    apply if_neg
    intro H
    exact h (H ▸ hr)

/-- Every actual q-labelled non-root occurrence has exactly one actual
parent r with q elsewhere among its distinct prime children. -/
theorem pratt_label_actual_parent_balance (q p : ℕ) (hp : p.Prime) :
    labelCost (prattLabelTest q) p=
      prattLabelTest q p+labelCost (prattLabelImmediateParentTest q) p := by
  induction p using Nat.strong_induction_on with
  | h p IH =>
    by_cases hP : p≤2
    · obtain rfl : p=2 := by have H:=hp.two_le; omega
      rw [labelCost,if_pos (by decide),labelCost,if_pos (by decide)]
      have hE : children 2=∅ := by simp [children]
      simp [prattLabelImmediateParentTest,hE]
    · rw [labelCost_step _ (lt_of_not_ge hP),labelCost_step _ (lt_of_not_ge hP)]
      have H : (∑ r∈children p,labelCost (prattLabelTest q) r)=
          ∑ r∈children p,(prattLabelTest q r+labelCost (prattLabelImmediateParentTest q) r) :=
        Finset.sum_congr rfl (fun r hr=>IH r (child_lt hr) (child_prime hr))
      rw [H,Finset.sum_add_distrib,pratt_label_parent_test_eq]

#print axioms pratt_label_actual_parent_balance
end
end Pratt
