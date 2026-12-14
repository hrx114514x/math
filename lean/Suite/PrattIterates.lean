import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
The exact arithmetic transition in the multiset-of-occurrences argument in
supplements/pratt/pressure/iterates.tex §4. It is unconditional and valid at
every iteration for every positive starting value.

This file proves the recurrence and an exact finite upper-bound transfer from
a queue certificate. It does not assert the existence of the full schedule
certificate from the arithmetic recurrence, or the analytic asymptotics.
-/
namespace Pratt
open scoped BigOperators

/-- A single discrete queue step: consume one of each currently present prime,
and replace it with all prime factors of p−1, with multiplicity. -/
theorem factorization_totient_step {n : ℕ} (hn : n ≠ 0) (q : ℕ) :
    n.totient.factorization q =
      (n.factorization q - 1) + ∑ p ∈ n.primeFactors, (p - 1).factorization q := by
  rw [Nat.totient_eq_prod_factorization hn, Nat.prod_factorization_eq_prod_primeFactors]
  rw [Nat.factorization_prod (fun p hp => mul_ne_zero
    (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
    (by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega))]
  simp only [Finsupp.finset_sum_apply]
  have hh (p : ℕ) (hp : p ∈ n.primeFactors) :
      (p ^ (n.factorization p - 1) * (p - 1)).factorization q =
      (if p = q then n.factorization q - 1 else 0) + (p - 1).factorization q := by
    have hp' := Nat.prime_of_mem_primeFactors hp
    rw [Nat.factorization_mul (pow_ne_zero _ hp'.ne_zero)
      (by have := hp'.two_le; omega), Finsupp.add_apply, hp'.factorization_pow]
    by_cases h : p = q
    · subst p; simp
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl hh, Finset.sum_add_distrib, Finset.sum_ite_eq', add_left_inj]
  by_cases hq : q ∈ n.primeFactors
  · simp [hq]
  · have hz : n.factorization q = 0 :=
      Finsupp.not_mem_support_iff.mp (by rwa [Nat.support_factorization])
    simp [hq,hz]

/-- The exact recurrence holds at any time k, not just for one input number. -/
theorem iterated_totient_queue {n : ℕ} (hn : 0 < n) (k q : ℕ) :
    ((Nat.totient^[k+1]) n).factorization q =
      (((Nat.totient^[k]) n).factorization q - 1) +
      ∑ p ∈ ((Nat.totient^[k]) n).primeFactors, (p - 1).factorization q := by
  have hpos (j : ℕ) : 0 < (Nat.totient^[j]) n := by
    induction j with
    | zero => exact hn
    | succ j ih => rw [Function.iterate_succ_apply']; exact Nat.totient_pos.mpr ih
  rw [Function.iterate_succ_apply']
  exact factorization_totient_step (hpos k).ne' q

/-- Integer double-counting form of the last step of the draft's queue bound.
The labels surviving at time k lie in a union of descendant sets D(p) over
long-lived ancestors p; h * a(p) ≥ k+1 is the long-life test.
If each D(p) has size ≤ w(p), and total weighted lifetime is ≤ h*budget,
then (k+1)*#survivors ≤ h²*budget. -/
theorem late_queue_bound {α β : Type*} [DecidableEq β]
    (active : Finset β) (ancestors : Finset α) (descendants : α → Finset β)
    (h k budget : ℕ) (a w : α → ℕ)
    (cover : active ⊆ ancestors.biUnion descendants)
    (size : ∀ p ∈ ancestors, (descendants p).card ≤ w p)
    (long : ∀ p ∈ ancestors, k + 1 ≤ h * a p)
    (budget_ok : (∑ p ∈ ancestors, a p * w p) ≤ h * budget) :
    (k+1) * active.card ≤ h^2 * budget := by
  have hcnt : active.card ≤ ∑ p ∈ ancestors, (descendants p).card :=
    (Finset.card_le_card cover).trans Finset.card_biUnion_le
  calc
    (k+1) * active.card ≤ (k+1) * (∑ p ∈ ancestors, (descendants p).card) :=
      Nat.mul_le_mul_left _ hcnt
    _ = ∑ p ∈ ancestors, (k+1) * (descendants p).card := Finset.mul_sum _ _ _
    _ ≤ ∑ p ∈ ancestors, h * (a p * w p) := by
      apply Finset.sum_le_sum
      intro p hp
      simpa only [mul_assoc] using Nat.mul_le_mul (long p hp) (size p hp)
    _ = h * (∑ p ∈ ancestors, a p * w p) := (Finset.mul_sum _ _ _).symm
    _ ≤ h * (h * budget) := Nat.mul_le_mul_left _ budget_ok
    _ = h^2 * budget := by ring

/-- Distinct actual parents dividing the current iterate each contribute an
occurrence of q. This is the draft's displayed multiplicity inequality prior
to substituting its conditional prime-progression estimate. -/
theorem distinct_parents_amplify {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime)
    (parents : Finset ℕ) (hsub : parents ⊆ n.primeFactors)
    (hcong : ∀ p ∈ parents, q ∣ p-1) :
    parents.card ≤ n.totient.factorization q := by
  have h : parents.card ≤ ∑ p ∈ n.primeFactors, (p - 1).factorization q := by
    calc
      parents.card = ∑ _p ∈ parents, (1 : ℕ) := by simp
      _ ≤ ∑ p ∈ parents, (p - 1).factorization q := by
        apply Finset.sum_le_sum
        intro p hp
        have hpp := (Nat.prime_of_mem_primeFactors (hsub hp)).two_le
        exact (hq.dvd_iff_one_le_factorization (by omega)).mp (hcong p hp)
      _ ≤ ∑ p ∈ n.primeFactors, (p - 1).factorization q :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  rw [factorization_totient_step hn]
  omega

/-- A fixed q-adic valuation decreases by at most one per Euler iteration. -/
theorem iterate_valuation_lower {n : ℕ} (hn : 0 < n) (k q : ℕ) :
    n.factorization q - k ≤ ((Nat.totient^[k]) n).factorization q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterated_totient_queue hn]
    omega

/-- Bottom-to-top chain, with each step witnessed by an actual prime child. -/
inductive PrimeChain : ℕ → ℕ → ℕ → Prop where
  | empty (p : ℕ) : PrimeChain p p 0
  | descend {q r p k : ℕ} : q ∈ (r - 1).primeFactors →
      PrimeChain r p k → PrimeChain q p (k+1)

theorem parent_of_totient_prime {n q : ℕ} (hn : n ≠ 0)
    (hq : q ∈ n.totient.primeFactors) :
    q ∈ n.primeFactors ∨ ∃ r ∈ n.primeFactors, q ∈ (r - 1).primeFactors := by
  by_contra! hf
  have hz : n.factorization q = 0 :=
    Finsupp.not_mem_support_iff.mp (by rw [Nat.support_factorization]; exact hf.1)
  have hp : 0 < n.totient.factorization q :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
  rw [factorization_totient_step hn, hz, Nat.zero_sub, zero_add] at hp
  have hsum : (∑ r ∈ n.primeFactors, (r - 1).factorization q) = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    exact Finsupp.not_mem_support_iff.mp (by rw [Nat.support_factorization]; exact hf.2 r hr)
  omega

/-- Every late label comes from an initial prime along a chain of at most k
genuine birth links. Persistence is treated separately in the induction. -/
theorem ancestry_of_iterated_totient {n : ℕ} (hn : 0 < n) (k q : ℕ)
    (hq : q ∈ ((Nat.totient^[k]) n).primeFactors) :
    ∃ p ∈ n.primeFactors, ∃ d ≤ k, PrimeChain q p d := by
  have hpos (j : ℕ) : 0 < (Nat.totient^[j]) n := by
    induction j with
    | zero => exact hn
    | succ j ih => rw [Function.iterate_succ_apply']; exact Nat.totient_pos.mpr ih
  induction k generalizing q with
  | zero => exact ⟨q,hq, 0, le_rfl, PrimeChain.empty q⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at hq
    rcases parent_of_totient_prime (hpos k).ne' hq with h | ⟨r,hr,hqr⟩
    · obtain ⟨p,hp,d,hd,hpath⟩ := ih q h
      exact ⟨p,hp,d,by omega,hpath⟩
    · obtain ⟨p,hp,d,hd,hpath⟩ := ih r hr
      exact ⟨p,hp,d+1,by omega,PrimeChain.descend hqr hpath⟩

#print axioms ancestry_of_iterated_totient
#print axioms distinct_parents_amplify
#print axioms iterate_valuation_lower
#print axioms factorization_totient_step
#print axioms iterated_totient_queue
#print axioms late_queue_bound
end Pratt
