import Suite.PrattV14CarmichaelValuations

namespace Pratt
noncomputable section
set_option maxHeartbeats 650000

def carValuationLoss (q : ℕ) : ℕ := if q=2 then 2 else 1

theorem carBlock_self_valuation_lower {q k : ℕ} (hq : q.Prime) :
    k-carValuationLoss q ≤ (carBlock q k).factorization q := by
  by_cases H : q=2 ∧ 3≤k
  · obtain ⟨rfl,hk⟩ := H
    rw [carBlock,if_pos ⟨rfl,hk⟩,carValuationLoss,if_pos rfl,hq.factorization_pow]
    simp
  · rw [carBlock,if_neg H,Nat.factorization_mul (pow_ne_zero _ hq.ne_zero)
      (by have := hq.two_le;omega),Finsupp.add_apply,hq.factorization_pow]
    simp only [Finsupp.single_eq_same]
    unfold carValuationLoss
    split <;> omega

/-- Actual λ loses at most one occurrence of each odd prime and two
    occurrences of 2 in a single step, regardless of all other factors. -/
theorem groupCarmichael_valuation_lower {n : ℕ} (hn : 0<n) (q : ℕ) :
    n.factorization q-carValuationLoss q ≤ (groupCarmichael n).factorization q := by
  by_cases H : q∈n.primeFactors
  · rw [groupCarmichael_factorization_exact hn]
    exact (carBlock_self_valuation_lower (Nat.prime_of_mem_primeFactors H)).trans
      (Finset.le_sup (f:=fun p => (carBlock p (n.factorization p)).factorization q) H)
  · have h0 : n.factorization q=0 := Finsupp.not_mem_support_iff.mp (by rwa [Nat.support_factorization])
    rw [h0]
    simp

theorem iterate_groupCarmichael_valuation_lower {n : ℕ} (hn : 0<n) (k q : ℕ) :
    n.factorization q-k*carValuationLoss q ≤ ((groupCarmichael^[k]) n).factorization q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have H := groupCarmichael_valuation_lower (groupCarmichael_iterate_pos hn k) q
    rw [Nat.succ_mul]
    omega

/-- Every genuine odd parent present in the input installs all powers
    contributed by p−1 in the next λ iterate. -/
theorem groupCarmichael_odd_parent_dvd {n p : ℕ} (hn : 0<n)
    (hp : p∈n.primeFactors) (hP : p≠2) : p-1 ∣ groupCarmichael n := by
  rw [groupCarmichael_prime_factorization hn]
  have H : p-1∣carBlock p (n.factorization p) := by simp [carBlock,hP]
  exact H.trans (Finset.dvd_lcm hp)

#print axioms groupCarmichael_valuation_lower
#print axioms iterate_groupCarmichael_valuation_lower
#print axioms groupCarmichael_odd_parent_dvd
end
end Pratt
