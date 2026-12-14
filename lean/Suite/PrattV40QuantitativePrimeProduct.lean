import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic

namespace QuantitativePratt
open scoped BigOperators

/-- The original squarefree target product bound needs no PNT:
every prime in (n,2n] divides the central binomial coefficient. -/
theorem source_prime_product_le_two_pow {n : ℕ} (hn : 0 < n) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ n < p ∧ p ≤ 2*n) :
    (∏ p ∈ T, p) ≤ 2^(4*n) := by
  have hD : (∏ p ∈ T, p) ∣ (n+n).choose n := by
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (hT p hp).1.prime
    · intro p hp
      have h := hT p hp
      exact h.1.dvd_choose_add h.2.1 h.2.1 (by omega)
  have hp : 0 < (n+n).choose n := Nat.choose_pos (by omega)
  exact (Nat.le_of_dvd hp hD).trans
    ((Nat.choose_le_two_pow _ _ (by omega)).le.trans (by
      exact Nat.pow_le_pow_right (by omega) (by omega)))

#print axioms source_prime_product_le_two_pow
end QuantitativePratt
