import Suite.PrattV14LargeLinksLogTail

namespace Pratt
open scoped BigOperators
noncomputable section

/-- Finite harmonic upper bound on the literal positive integer labels. -/
theorem pratt_harmonic_upper (n : ℕ) (hn : 0 < n) :
    (∑ m ∈ Finset.Icc 1 n, 1/(m:ℝ)) ≤ 1+Real.log (n:ℝ) := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases h : n=0
      · subst n
        simp
      have hnP : 0<n := Nat.pos_of_ne_zero h
      have hN : (0:ℝ)<n := by exact_mod_cast hnP
      have hN1 : (0:ℝ)<((n+1:ℕ):ℝ) := by positivity
      have H := Real.log_le_sub_one_of_pos (div_pos hN hN1)
      rw [Real.log_div hN.ne' hN1.ne'] at H
      have H' : (n:ℝ)/((n+1:ℕ):ℝ)-1=-(1/((n+1:ℕ):ℝ)) := by
        push_cast
        field_simp [show (n:ℝ)+1≠0 by positivity] <;> ring
      rw [H'] at H
      have hi : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
        ext x
        simp only [Finset.mem_Icc,Finset.mem_insert]
        omega
      rw [hi,Finset.sum_insert (by simp [Finset.mem_Icc])]
      linarith [ih hnP]

/-- The elementary telescoping reciprocal-product bound for all integer n≥2. -/
theorem pratt_reciprocal_adjacent_sum (n : ℕ) (hn : 1≤n) :
    (∑ m ∈ Finset.Icc 2 n, 1/((m:ℝ)*((m:ℝ)-1))) = 1-1/(n:ℝ) := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases h : n=0
      · subst n
        simp
      have hnP : 1≤n := Nat.pos_of_ne_zero h
      have hN : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero h
      have hi : Finset.Icc 2 (n+1) = insert (n+1) (Finset.Icc 2 n) := by
        ext x
        simp only [Finset.mem_Icc,Finset.mem_insert]
        omega
      rw [hi,Finset.sum_insert (by simp [Finset.mem_Icc]),ih hnP]
      push_cast
      rw [add_sub_cancel_right]
      field_simp [hN.ne',show (n:ℝ)+1≠0 by positivity]
      ring

/-- Uniform Euler budget used by the totient-weighted two-step path sum.
    No distribution-of-primes hypothesis enters the convergence. -/
theorem pratt_reciprocal_adjacent_prime_product (N : ℕ) (hN : 1≤N)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 2 N) :
    (∏ p ∈ S, (1+1/((p:ℝ)*((p:ℝ)-1)))) ≤ Real.exp 1 := by
  have hn (p : ℕ) (hp : p ∈ Finset.Icc 2 N) :
      (0:ℝ)≤1/((p:ℝ)*((p:ℝ)-1)) := by
    have hP : (2:ℝ)≤p := by exact_mod_cast (Finset.mem_Icc.mp hp).1
    exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
  have H :=
    Finset.sum_le_sum_of_subset_of_nonneg hS (fun p hp _ => hn p hp)
  have Hprod : (∏ p ∈ S, (1+1/((p:ℝ)*((p:ℝ)-1)))) ≤
      ∏ p ∈ S, Real.exp (1/((p:ℝ)*((p:ℝ)-1))) := by
    apply Finset.prod_le_prod
    · intro p hp
      linarith [hn p (hS hp)]
    · intro p hp
      simpa only [add_comm] using Real.add_one_le_exp (1/((p:ℝ)*((p:ℝ)-1)))
  refine Hprod.trans ?_
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  exact H.trans ((pratt_reciprocal_adjacent_sum N hN).trans_le
    (sub_le_self _ (by positivity)))

#print axioms pratt_harmonic_upper
#print axioms pratt_reciprocal_adjacent_prime_product
end
end Pratt
