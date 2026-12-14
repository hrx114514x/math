import Suite.PrattV40QuantitativeMultiAssignmentBudget

namespace QuantitativePratt
open scoped BigOperators
open Classical

def sourceTargetPrimeInterval (n a : ℕ) : Finset ℕ :=
  (Finset.Ioc (1000^a*n) (2*(1000^a*n))).filter Nat.Prime

theorem mem_sourceTargetPrimeInterval {n a p : ℕ} :
    p ∈ sourceTargetPrimeInterval n a ↔ p.Prime ∧ 1000^a*n < p ∧ p ≤ 2*(1000^a*n) := by
  simp [sourceTargetPrimeInterval,and_assoc,and_left_comm,and_comm]

theorem source_target_intervals_ordered {n a b p q : ℕ} (hn : 0 < n) (hab : a < b)
    (hp : p ∈ sourceTargetPrimeInterval n a) (hq : q ∈ sourceTargetPrimeInterval n b) : p < q := by
  have hpow := Nat.pow_le_pow_right (show (0:ℕ) < 1000 by decide) (Nat.succ_le_of_lt hab)
  rw [pow_succ] at hpow
  have h1 := Nat.mul_le_mul_right n hpow
  have h2 : 2*((1000:ℕ)^a*n) ≤ ((1000:ℕ)^a*1000)*n := by
    calc
      _ ≤ 1000*((1000:ℕ)^a*n) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring
  exact ((mem_sourceTargetPrimeInterval.mp hp).2.2.trans (h2.trans h1)).trans_lt
    (mem_sourceTargetPrimeInterval.mp hq).2.1

theorem source_target_intervals_disjoint {n a b : ℕ} (hn : 0 < n) (hab : a ≠ b) :
    Disjoint (sourceTargetPrimeInterval n a) (sourceTargetPrimeInterval n b) := by
  apply Finset.disjoint_left.mpr
  intro p ha hb
  rcases lt_or_gt_of_ne hab with h | h
  · exact (Nat.lt_irrefl _ (source_target_intervals_ordered hn h ha hb))
  · exact (Nat.lt_irrefl _ (source_target_intervals_ordered hn h hb ha))

#print axioms source_target_intervals_ordered
#print axioms source_target_intervals_disjoint
end QuantitativePratt
