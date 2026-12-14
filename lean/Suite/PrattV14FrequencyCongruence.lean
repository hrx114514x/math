import Suite.PrattSieve
import Mathlib.Data.Nat.Squarefree
import Mathlib.RingTheory.Coprime.Lemmas

namespace Pratt
open scoped BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem squarefree_dvd_iff_all_primeFactors {D N : ℕ} (hD : Squarefree D) :
    D ∣ N ↔ ∀ p ∈ D.primeFactors, p∣N := by
  constructor
  · exact fun H p hp => (Nat.dvd_of_mem_primeFactors hp).trans H
  · intro H
    rw [← Nat.prod_primeFactors_of_squarefree hD]
    apply Finset.prod_dvd_of_isRelPrime
    · intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).mpr hpq)
    · exact H

/-- For a squarefree full modulus the coefficient in the relaxed
    coordinate equation is nonzero exactly at those denominators
    that have this prime. -/
theorem local_frequency_coefficient_nonzero {D r p : ℕ}
    (hD : Squarefree D) (hr : r∣D) (hp : p∈D.primeFactors) :
    ((D/r : ℕ) : ZMod p) ≠ 0 ↔ p ∣ r := by
  have hP := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have Hd := Nat.div_mul_cancel hr
  have hsq := (Nat.squarefree_iff_prime_squarefree.mp hD) p hP
  rw [ne_eq,ZMod.natCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro H
    have HD : p ∣ D/r*r := by rw [Hd]; exact hpd
    exact (hP.dvd_mul.mp HD).resolve_left H
  · intro H Hr
    apply hsq
    rw [← Hd]
    exact mul_dvd_mul Hr H

/-- Direct equivalence of the manuscript's global frequency congruence
    and the actual prime-coordinate equations, with all coefficients
    outside the occurrences arriving as literal zero. This does not yet
    supply the CRT equivalence between tuples of local and global residues. -/
theorem frequency_congruence_iff_local (D : ℕ) (hD : Squarefree D)
    (r a : ι → ℕ) (hr : ∀ i, r i ∣ D) :
    D ∣ (∑ i, a i*(D/r i)) ↔ ∀ p ∈ D.primeFactors,
      (∑ i ∈ Finset.univ.filter (fun i => p∣r i),
        ((D/r i : ℕ) : ZMod p)*(a i : ZMod p)) = 0 := by
  rw [squarefree_dvd_iff_all_primeFactors hD]
  apply forall_congr'
  intro p
  apply imp_congr_right
  intro hp
  rw [← ZMod.natCast_zmod_eq_zero_iff_dvd]
  simp only [Nat.cast_sum,Nat.cast_mul,Finset.sum_filter]
  suffices HE : (∑ i, (a i : ZMod p)*((D/r i : ℕ):ZMod p)) =
      ∑ i, if p∣r i then ((D/r i : ℕ):ZMod p)*(a i : ZMod p) else 0 by rw [HE]
  apply Finset.sum_congr rfl
  intro i _
  by_cases H : p ∣ r i
  · rw [if_pos H,mul_comm]
  · have HZ : ((D/r i : ℕ) : ZMod p) = 0 := by
      by_contra hC; exact H ((local_frequency_coefficient_nonzero hD (hr i) hp).mp hC)
    simp [H,HZ]

#print axioms local_frequency_coefficient_nonzero
#print axioms frequency_congruence_iff_local
end
end Pratt
