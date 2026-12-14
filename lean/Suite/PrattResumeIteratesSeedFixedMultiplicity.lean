import Suite.PrattResumeIteratesSeedFixedBonferroni

namespace Pratt
open scoped BigOperators
open Classical
noncomputable section
set_option maxHeartbeats 5500000

private theorem pratt_fixed_spread_nonempty_scale (A : Finset ℕ) (θ : ℝ)
    (N a : ℕ) (hA : ∀ q∈A,N≤q^a) (k p : ℕ)
    (hW : (prattFixedSpreadWords A θ k p).Nonempty) : N≤p^a := by
  induction k generalizing p with
  | zero =>
    rw [prattFixedSpreadWords] at hW
    split at hW
    · rename_i h
      exact hA p h.1
    · simpa using hW
  | succ k ih =>
    rw [prattFixedSpreadWords] at hW
    split at hW
    · obtain ⟨v,hv⟩ := hW
      obtain ⟨q,hq,hv'⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨u,hu,_⟩ := Finset.mem_image.mp hv'
      have hq' := (Finset.mem_filter.mp hq).1
      obtain ⟨hqP,hqD,hp0⟩ := Nat.mem_primeFactors.mp hq'
      have hqp : q≤p := (Nat.le_of_dvd (Nat.pos_of_ne_zero hp0) hqD).trans (Nat.sub_le p 1)
      exact (ih q ⟨u,hu⟩).trans (Nat.pow_le_pow_left hqp _)
    · simpa using hW

private theorem pratt_fixed_spread_large_factor_card
    (S : Finset ℕ) (N p a : ℕ) (hN : 2≤N) (hp : p.Prime) (hpn : p≤2*N)
    (hS : ∀ q∈S,q.Prime ∧ q∣p-1 ∧ N≤q^a) : S.card≤2*a := by
  have hp0 : 0<p-1 := by have := hp.two_le; omega
  have hD : (∏ q∈S,q)∣p-1 := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro q hq r hr hne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS q hq).1 (hS r hr).1).mpr hne)
    · exact fun q hq=>(hS q hq).2.1
  have H := (Nat.le_of_dvd hp0 hD).trans (show p-1≤2*N by omega)
  have HP : N^S.card≤(2*N)^a := calc
    _ = ∏ _q∈S,N := (Finset.prod_const _).symm
    _ ≤ ∏ q∈S,q^a := Finset.prod_le_prod' (fun q hq=>(hS q hq).2.2)
    _ = (∏ q∈S,q)^a := (Finset.prod_pow S a (fun q=>q))
    _ ≤ _ := Nat.pow_le_pow_left H _
  have HPN : (2*N)^a ≤ N^(2*a) := by
    rw [show 2*a=a+a by omega,pow_add,mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hN _)
  exact (Nat.pow_le_pow_iff_right (by omega : 1<N)).mp (HP.trans HPN)

/-- Whole deterministic multiplicity bound used when removing P's
exceptional prime labels inside the fixed spread. With seeds at
least N^(1/a), any top ≤2N has at most (2a)^k literal words. -/
theorem pratt_fixed_spread_bounded_prefixes (A : Finset ℕ) (θ : ℝ)
    (N a : ℕ) (hN : 2≤N) (hA : ∀ q∈A,N≤q^a) (k p : ℕ) (hp : p≤2*N) :
    (prattFixedSpreadWords A θ k p).card≤(2*a)^k := by
  induction k generalizing p with
  | zero =>
    rw [prattFixedSpreadWords,pow_zero]
    split <;> simp
  | succ k ih =>
    by_cases hpP : p.Prime
    · rw [pratt_fixed_spread_word_count_succ A θ k p hpP]
      let C := (p-1).primeFactors.filter (fun q : ℕ=>(q:ℝ)≤(p:ℝ)^θ)
      let B := C.filter (fun q=>(prattFixedSpreadWords A θ k q).Nonempty)
      have hSum : (∑ q∈C,(prattFixedSpreadWords A θ k q).card)=
          ∑ q∈B,(prattFixedSpreadWords A θ k q).card := by
        have H : (∑ q∈B,(prattFixedSpreadWords A θ k q).card)=
            ∑ q∈C,if (prattFixedSpreadWords A θ k q).Nonempty then
              (prattFixedSpreadWords A θ k q).card else 0 := Finset.sum_filter _ _
        rw [H]
        apply Finset.sum_congr rfl
        intro q hq
        by_cases h : (prattFixedSpreadWords A θ k q).Nonempty
        · simp only [h,if_true]
        · rw [if_neg h,Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty]
      change (∑ q∈C,(prattFixedSpreadWords A θ k q).card)≤_
      rw [hSum]
      have hB (q : ℕ) (hq : q∈B) : q.Prime ∧ q∣p-1 ∧ N≤q^a := by
        obtain ⟨hqC,hqW⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqP,hqD,_⟩ := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hqC).1
        exact ⟨hqP,hqD,pratt_fixed_spread_nonempty_scale A θ N a hA k q hqW⟩
      have hC := pratt_fixed_spread_large_factor_card B N p a hN hpP hp hB
      calc
        _ ≤ ∑ _q∈B,(2*a)^k := by
          apply Finset.sum_le_sum
          intro q hq
          have hp0 : 0<p-1 := by have := hpP.two_le; omega
          exact ih q ((Nat.le_of_dvd hp0 (hB q hq).2.1).trans ((Nat.sub_le p 1).trans hp))
        _ ≤ _ := by
          rw [Finset.sum_const,nsmul_eq_mul,pow_succ,mul_comm ((2*a)^k) (2*a)]
          exact Nat.mul_le_mul_right _ hC
    · rw [prattFixedSpreadWords,if_neg hpP]
      simp

#print axioms pratt_fixed_spread_bounded_prefixes
end
end Pratt

