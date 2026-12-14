import Suite.PrattV14MomentSelected

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000

/-- Actual primitive congruence yields the required independent-slot
    combinatorics without any postulated prime-coverage condition.
    Every selected slot retains at least a square root of its denominator's
    modulus in primes shared with unselected slots. -/
theorem primitive_frequency_selected_divisors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : ℕ) (hD : Squarefree D) (r a : ι→ℕ)
    (hr : ∀ i, r i∣D) (ha : ∀ i, (a i).Coprime (r i))
    (hc : D∣∑ i,a i*(D/r i)) :
    ∃ T : Finset ι, Fintype.card ι ≤ 2*T.card ∧ ∀ i∈T,
      r i ≤ (∏ p∈(r i).primeFactors.filter (fun p=> ∃ j∉T,p∈(r j).primeFactors),p)^2 := by
  apply squarefree_moment_selected_divisors r (fun i => hD.squarefree_of_dvd (hr i))
  intro i p hp
  have hP := Nat.prime_of_mem_primeFactors hp
  have hpr := Nat.dvd_of_mem_primeFactors hp
  have hpD := hpr.trans (hr i)
  have hsq := (Nat.squarefree_iff_prime_squarefree.mp hD) p hP
  obtain ⟨j,_,hji,hj⟩ := primitive_denominator_prime_repeats Finset.univ a r D p i
    (Finset.mem_univ i) hP hpr hpD hsq (fun j _ => hr j) (fun j _ => ha j) hc
  refine ⟨j,hji,Nat.mem_primeFactors.mpr ⟨hP,hj,?_⟩⟩
  intro H
  exact hD.ne_zero (zero_dvd_iff.mp (H ▸ hr j))

#print axioms primitive_frequency_selected_divisors
end
end Pratt
