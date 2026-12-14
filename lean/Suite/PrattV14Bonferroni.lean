import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

namespace Pratt
open scoped BigOperators
set_option maxHeartbeats 650000

theorem trunc_alternating_choose (m k : ℕ) :
    (∑ j ∈ Finset.range (k+1), (-1:ℤ)^j*(Nat.choose (m+1) j:ℤ)) =
      (-1:ℤ)^k*(Nat.choose m k:ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,ih,Nat.choose_succ_succ,Nat.cast_add,pow_succ]
    ring

/-- The genuine even truncation of inclusion-exclusion in one band at
    one integer: a factor counted once for every subset of precisely
    those band primes which lie in its forbidden classes. -/
def evenBandIE {α : Type*} [DecidableEq α] (S : Finset α) (A : α→Prop)
    [DecidablePred A] (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (2*k+1),(-1:ℤ)^j*((S.filter A).powersetCard j).card

theorem evenBandIE_zero_forbidden {α : Type*} [DecidableEq α] (S : Finset α) (A : α→Prop)
    [DecidablePred A] (k : ℕ) (h : S.filter A=∅) : evenBandIE S A k=1 := by
  unfold evenBandIE
  rw [h]
  simp only [Finset.card_powersetCard,Finset.card_empty]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]
  · simp

theorem evenBandIE_counts {α : Type*} [DecidableEq α] (S : Finset α) (A : α→Prop)
    [DecidablePred A] (k : ℕ) :
    evenBandIE S A k =
      if S.filter A=∅ then 1 else (Nat.choose ((S.filter A).card-1) (2*k):ℤ) := by
  by_cases H : S.filter A=∅
  · rw [if_pos H,evenBandIE_zero_forbidden S A k H]
  · rw [if_neg H]
    unfold evenBandIE
    simp only [Finset.card_powersetCard]
    have hN : 0<(S.filter A).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr H)
    have Hn : (S.filter A).card-1+1 = (S.filter A).card := by omega
    have Ht := trunc_alternating_choose ((S.filter A).card-1) (2*k)
    rw [Hn,pow_mul] at Ht
    norm_num at Ht
    exact Ht

theorem evenBandIE_nonneg {α : Type*} [DecidableEq α] (S : Finset α) (A : α→Prop)
    [DecidablePred A] (k : ℕ) : 0 ≤ evenBandIE S A k := by
  rw [evenBandIE_counts]
  split <;> exact_mod_cast (by positivity : 0 ≤ (_ : ℕ))

/-- Product of even truncations is a majorant for the event avoiding
    every forbidden class in every band; this finite claim does not
    assume stochastic independence of the prime-residue events. -/
theorem multiBandEvenIE_majorant {α β : Type*} [DecidableEq α]
    (bands : Finset β) (S : β→Finset α) (A : α→Prop) [DecidablePred A] (k : β→ℕ) :
    (if ∀ i ∈ bands,(S i).filter A=∅ then (1:ℤ) else 0) ≤
      ∏ i∈bands,evenBandIE (S i) A (k i) := by
  classical
  by_cases H : ∀ i∈bands,(S i).filter A=∅
  · rw [if_pos H]
    exact le_of_eq (Finset.prod_eq_one (fun i hi => evenBandIE_zero_forbidden (S i) A (k i) (H i hi))).symm
  · rw [if_neg H]
    exact Finset.prod_nonneg (fun i _ => evenBandIE_nonneg (S i) A (k i))

#print axioms trunc_alternating_choose
#print axioms evenBandIE_counts
#print axioms multiBandEvenIE_majorant
end Pratt
