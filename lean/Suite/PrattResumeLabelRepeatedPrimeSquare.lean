import Suite.PrattResumeLabelCentered
import Suite.PrattResumeLabelRepeatedPrimeBudget

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2700000

theorem pratt_repeated_prime_log_as_divisibility (X n : ℕ) (hn : 0<n) (hnX : n≤X) :
    prattRepeatedPrimeLog n =
      prattDivisibilityWeight ((Finset.Icc 2 X).filter Nat.Prime ×ˢ Finset.Icc 2 X)
        (fun i=>i.1^i.2) (fun i=>Real.log (i.1:ℝ)) n := by
  let P := (Finset.Icc 2 X).filter Nat.Prime
  let K := Finset.Icc 2 X
  unfold prattRepeatedPrimeLog prattDivisibilityWeight
  change (∑ q∈n.primeFactors,_) = ∑ i∈P×ˢK,_
  rw [Finset.sum_product]
  have hSub : n.primeFactors⊆P := by
    intro q hq
    have H := Nat.prime_of_mem_primeFactors hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨H.two_le,(Nat.le_of_mem_primeFactors hq).trans hnX⟩,H⟩
  have hF (q : ℕ) (hq : q∈P) : (∑ k∈K,if q^k∣n then Real.log (q:ℝ) else 0) =
      ((n.factorization q-1:ℕ):ℝ)*Real.log (q:ℝ) := by
    have hp := (Finset.mem_filter.mp hq).2
    let e := n.factorization q
    have hExp : e≤X := by
      have H := Nat.le_of_dvd hn ((hp.pow_dvd_iff_le_factorization hn.ne').mpr (show e≤n.factorization q by rfl))
      exact (Nat.lt_two_pow_self (n:=e)).le.trans ((pow_le_pow_left' hp.two_le e).trans (H.trans hnX))
    rw [←Finset.sum_filter]
    have E : K.filter (fun k=>q^k∣n)=Finset.Icc 2 e := by
      ext k
      simp only [K,Finset.mem_filter,Finset.mem_Icc,hp.pow_dvd_iff_le_factorization hn.ne']
      change (2≤k ∧ k≤X) ∧ k≤e ↔ 2≤k ∧ k≤e
      omega
    rw [E,Finset.sum_const,Nat.card_Icc,nsmul_eq_mul]
    congr 2
  rw [Finset.sum_congr rfl hF]
  apply Finset.sum_subset hSub
  intro p hp hp'
  have H : n.factorization p=0 := by
    simpa only [←Nat.support_factorization,Finsupp.mem_support_iff,ne_eq,not_not] using hp'
  simp [H]

/-- Original-source uniform O(X) repeated-label loss on true n≤X. -/
theorem pratt_repeated_prime_log_square_bound :
    ∃ C : ℝ,0≤C ∧ ∀ X : ℕ,
      ∑ n∈Finset.Icc 1 X,(prattRepeatedPrimeLog n)^2≤C*(X:ℝ) := by
  obtain ⟨C,hC,HC⟩:=pratt_repeated_prime_lcm_budget
  refine ⟨C,hC,fun X=>?_⟩
  let P := (Finset.Icc 2 X).filter Nat.Prime
  let K := Finset.Icc 2 X
  let D (i : ℕ×ℕ) := i.1^i.2
  let W (i : ℕ×ℕ) := Real.log (i.1:ℝ)
  have hP (p : ℕ) (hp : p∈P) := (Finset.mem_filter.mp hp).2
  have hK (k : ℕ) (hk : k∈K) := (Finset.mem_Icc.mp hk).1
  have HE :
      ∑ n∈Finset.Icc 1 X,(prattRepeatedPrimeLog n)^2=
        ∑ n∈Finset.Icc 1 X,(prattDivisibilityWeight (P×ˢK) D W n)^2 := by
    apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨h₁,h₂⟩:=Finset.mem_Icc.mp hn
    rw [pratt_repeated_prime_log_as_divisibility X n h₁ h₂]
  rw [HE]
  apply (pratt_divisibility_second_moment (P×ˢK) D W X ?_ ?_).trans
  · apply (mul_le_mul_of_nonneg_left (HC P K hP hK) (by positivity : 0≤(X:ℝ))).trans_eq
    ring
  · intro i hi
    have H := (hP i.1 (Finset.mem_product.mp hi).1).pos
    unfold D
    positivity
  · intro i hi
    exact Real.log_nonneg (by exact_mod_cast (hP i.1 (Finset.mem_product.mp hi).1).one_lt.le)

#print axioms pratt_repeated_prime_log_square_bound
end
end Pratt
