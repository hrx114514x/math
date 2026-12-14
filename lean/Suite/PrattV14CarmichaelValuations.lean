import Suite.PrattV14CarmichaelProgram

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000

theorem pos_finset_lcm_of_pos {α : Type*} [DecidableEq α] (S : Finset α) (f : α→ℕ)
    (hF : ∀ i∈S,0<f i) : 0<S.lcm f := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hI ih =>
      rw [Finset.lcm_insert]
      exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (hF i (Finset.mem_insert_self _ _)).ne'
        (ih (fun j hj => hF j (Finset.mem_insert_of_mem hj))).ne')

theorem factorization_finset_lcm_actual {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α→ℕ) (hF : ∀ i∈S,0<f i) (q : ℕ) :
    (S.lcm f).factorization q = S.sup (fun i => (f i).factorization q) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hI ih =>
      rw [Finset.lcm_insert,Finset.sup_insert]
      have hf₁ := (hF i (Finset.mem_insert_self _ _)).ne'
      have hs (j : α) (hj : j∈S) := hF j (Finset.mem_insert_of_mem hj)
      have hf₂ := (pos_finset_lcm_of_pos S f hs).ne'
      change (Nat.lcm (f i) (S.lcm f)).factorization q =
        (f i).factorization q ⊔ S.sup (fun i => (f i).factorization q)
      rw [Nat.factorization_lcm hf₁ hf₂,Finsupp.sup_apply,ih hs]

theorem groupCarmichael_factorization_exact {n : ℕ} (hn : 0<n) (q : ℕ) :
    (groupCarmichael n).factorization q =
      n.primeFactors.sup (fun p => (carBlock p (n.factorization p)).factorization q) := by
  rw [groupCarmichael_prime_factorization hn]
  apply factorization_finset_lcm_actual
  intro p hp
  have hP := Nat.prime_of_mem_primeFactors hp
  have hK : 0<n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
  rw [← groupCarmichael_prime_power hP hK]
  exact groupCarmichael_pos (pow_pos hP.pos _)

/-- Unlike the Euler sum, actual Carmichael prime multiplicities use
    the maximum over the individual prime-power factors. -/
theorem iterate_groupCarmichael_factorization {n : ℕ} (hn : 0<n) (k q : ℕ) :
    ((groupCarmichael^[k+1]) n).factorization q =
      ((groupCarmichael^[k]) n).primeFactors.sup
        (fun p => (carBlock p (((groupCarmichael^[k]) n).factorization p)).factorization q) := by
  rw [Function.iterate_succ_apply']
  exact groupCarmichael_factorization_exact (groupCarmichael_iterate_pos hn k) q

theorem groupCarmichaelDepth_prime_power_product (S : Finset ℕ) (e : ℕ→ℕ)
    (hS : ∀ p∈S,p.Prime) :
    groupCarmichaelDepth (∏ p∈S,p^e p) =
      S.sup (fun p => groupCarmichaelDepth (p^e p)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
      have hp := hS p (Finset.mem_insert_self _ _)
      have hh (q : ℕ) (hq : q∈S) := hS q (Finset.mem_insert_of_mem hq)
      have hcop : (p^e p).Coprime (∏ q∈S,q^e q) := by
        apply Nat.Coprime.prod_right
        intro q hq
        have hne : p≠q := by intro he; exact hpS (he ▸ hq)
        exact Nat.coprime_pow_primes _ _ hp (hh q hq) hne
      have h₁ : 0<p^e p := pow_pos hp.pos _
      have h₂ : 0<∏ q∈S,q^e q := Finset.prod_pos (fun q hq => pow_pos (hh q hq).pos _)
      rw [Finset.prod_insert hpS,← hcop.lcm_eq_mul,groupCarmichaelDepth_lcm h₁ h₂,
        Finset.sup_insert,ih hh]
      try rfl

theorem groupCarmichaelDepth_prime_factorization {n : ℕ} (hn : 0<n) :
    groupCarmichaelDepth n = n.primeFactors.sup
      (fun p => groupCarmichaelDepth (p^n.factorization p)) := by
  have Hprod : (∏ p∈n.primeFactors,p^n.factorization p) = n := by
    rw [← Nat.support_factorization]
    exact Nat.factorization_prod_pow_eq_self hn.ne'
  conv_lhs => rw [← Hprod]
  exact groupCarmichaelDepth_prime_power_product _ _ (fun p hp => Nat.prime_of_mem_primeFactors hp)

#print axioms iterate_groupCarmichael_factorization
#print axioms groupCarmichaelDepth_prime_factorization
end
end Pratt
