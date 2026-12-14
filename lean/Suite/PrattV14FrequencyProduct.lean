import Suite.PrattV14FrequencyFiber
import Mathlib.SetTheory.Cardinal.Finite

namespace Pratt
open scoped BigOperators
noncomputable section

variable {P : Type*} [Fintype P] (p : P → ℕ) [∀ j, Fact (p j).Prime]
variable (I : P → Type*) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]

def LocalFrequencySolutions (a : (j : P) → I j → ZMod (p j)) (b : (j : P) → ZMod (p j)) :=
  (j : P) → {v : I j → ZMod (p j) // (∑ i,a j i*v i) = b j}

/-- Independent prime-coordinate choices on the relaxed congruence.
Every coordinate except one prescribed occurrence of each prime is truly free. -/
def frequencyProductEquiv (a : (j : P) → I j → ZMod (p j)) (b : (j : P) → ZMod (p j))
    (d : (j : P) → I j) (hd : ∀ j, a j (d j) ≠ 0) :
    LocalFrequencySolutions p I a b ≃ ((j : P) → {i : I j // i ≠ d j} → ZMod (p j)) :=
  Equiv.piCongrRight (fun j => affineFiberEquiv (a j) (d j) (hd j) (b j))

/-- The exact count p^(#occurrences−1) is paid once per prime.
This is the source's solution-count calculation after CRT coordinates
have been introduced, independent of the numerical sieve bounds. -/
theorem frequency_product_card (a : (j : P) → I j → ZMod (p j))
    (b : (j : P) → ZMod (p j)) (d : (j : P) → I j) (hd : ∀ j, a j (d j) ≠ 0) :
    Nat.card (LocalFrequencySolutions p I a b) =
      ∏ j : P, (p j)^(Fintype.card (I j)-1) := by
  classical
  rw [Nat.card_congr (frequencyProductEquiv p I a b d hd), Nat.card_eq_fintype_card, Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro j _
  haveI : NeZero (p j) := ⟨(Fact.out : (p j).Prime).ne_zero⟩
  rw [Fintype.card_pi,Finset.prod_const,Finset.card_univ,ZMod.card]
  have hc := Fintype.card_subtype_compl (fun i : I j => i = d j)
  simpa using congrArg (fun e : ℕ => (p j)^e) hc

theorem frequency_count_times_modulus (a : (j : P) → I j → ZMod (p j))
    (b : (j : P) → ZMod (p j)) (d : (j : P) → I j) (hd : ∀ j, a j (d j) ≠ 0) :
    (∏ j : P,p j)*Nat.card (LocalFrequencySolutions p I a b) =
      ∏ j : P, (p j)^(Fintype.card (I j)) := by
  rw [frequency_product_card p I a b d hd, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  have h0 : 0 < Fintype.card (I j) := Fintype.card_pos_iff.mpr ⟨d j⟩
  rw [mul_comm,← pow_succ,show Fintype.card (I j)-1+1=Fintype.card (I j) by omega]

#print axioms frequency_product_card
#print axioms frequency_count_times_modulus
end
end Pratt
