import Suite.PrattV14SieveEvenSubset

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1900000

def prattLabelTruncatedIE {α : Type*} [DecidableEq α] (S : Finset α)
    (A : α→Prop) [DecidablePred A] (K : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (K+1),(-1:ℤ)^j*((S.filter A).powersetCard j).card

theorem pratt_label_ie_count_formula {α : Type*} [DecidableEq α] (S : Finset α)
    (A : α→Prop) [DecidablePred A] (K : ℕ) :
    prattLabelTruncatedIE S A K =
      if S.filter A=∅ then 1 else (-1:ℤ)^K*(Nat.choose ((S.filter A).card-1) K:ℤ) := by
  by_cases H : S.filter A=∅
  · rw [if_pos H,prattLabelTruncatedIE,H]
    simp only [Finset.card_powersetCard,Finset.card_empty]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]
    · simp
  · rw [if_neg H,prattLabelTruncatedIE]
    simp only [Finset.card_powersetCard]
    have hN : 0<(S.filter A).card :=
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr H)
    simpa only [show (S.filter A).card-1+1=(S.filter A).card by omega] using
      trunc_alternating_choose ((S.filter A).card-1) K

theorem pratt_label_ie_bracket {α : Type*} [DecidableEq α] (S : Finset α)
    (A : α→Prop) [DecidablePred A] (k : ℕ) :
    prattLabelTruncatedIE S A (2*k+1)≤(if S.filter A=∅ then (1:ℤ) else 0) ∧
      (if S.filter A=∅ then (1:ℤ) else 0)≤prattLabelTruncatedIE S A (2*k) := by
  rw [pratt_label_ie_count_formula,pratt_label_ie_count_formula]
  split
  · simp
  · rw [pow_succ,pow_mul]
    norm_num

/-- Truncation expansion valid for either parity; the odd lower bound is
    needed for the two-sided Cramér model estimate. -/
theorem pratt_label_ie_expansion {α : Type*} [DecidableEq α] (S : Finset α)
    (A : α→Prop) [DecidablePred A] (K : ℕ) :
    prattLabelTruncatedIE S A K =
      ∑ V∈boundedSieveSubsets S K,if ∀ x∈V,A x then (-1:ℤ)^(V.card) else 0 := by
  classical
  rw [←Finset.sum_filter,boundedSieveSubsets_filter,boundedSieveSubsets_biUnion]
  rw [Finset.sum_biUnion ((S.filter A).pairwise_disjoint_powersetCard.set_pairwise _)]
  unfold prattLabelTruncatedIE
  apply Finset.sum_congr rfl
  intro j _
  have he (V : Finset α) (hV : V∈(S.filter A).powersetCard j) :
      (-1:ℤ)^V.card=(-1:ℤ)^j := by rw [(Finset.mem_powersetCard.mp hV).2]
  rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul,mul_comm]

#print axioms pratt_label_ie_bracket
#print axioms pratt_label_ie_expansion
end
end Pratt
