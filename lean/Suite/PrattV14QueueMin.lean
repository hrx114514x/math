import Suite.PrattV14LateQueue

namespace Pratt
open scoped BigOperators
noncomputable section

theorem distinct_prime_count_log {n : ℕ} (hn : 0<n) :
    Real.log 2 * (n.primeFactors.card:ℝ) ≤ Real.log n := by
  have H (p : ℕ) (hp : p∈n.primeFactors) :
      Real.log 2 ≤ (n.factorization p:ℝ)*Real.log p := by
    have hp' := Nat.prime_of_mem_primeFactors hp
    have h1 : 1 ≤ n.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
    have hc : (2:ℝ) ≤ p := by exact_mod_cast hp'.two_le
    calc
      _ ≤ Real.log p := Real.log_le_log (by norm_num) hc
      _ = 1*Real.log p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast h1)
        (Real.log_nonneg (by linarith only [hc]))
  have Hsum := Finset.sum_le_sum H
  rw [queueSolution_log_sum n] at Hsum
  simpa [Finset.sum_const,nsmul_eq_mul,mul_comm] using Hsum

/-- Both regimes of the source's deterministic queue bound, with explicit
    constant and the slightly stronger denominator k+1 in the late branch. -/
theorem totient_late_queue_min {n : ℕ} (hn : 0<n) (k : ℕ) :
    ((phiAt n k).primeFactors.card:ℝ) ≤
      (2/Real.log 2)*Real.log n *
        min 1 ((initialHeight n:ℝ)^2 / ((k+1:ℕ):ℝ)) := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_n : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hk : 0 < ((k+1:ℕ):ℝ) := by positivity
  have hc : 0 ≤ (2/Real.log 2)*Real.log n := mul_nonneg (by positivity) h_n
  rw [mul_min_of_nonneg _ _ hc]
  apply le_min
  · rw [mul_one]
    have H := distinct_prime_count_log (phiAt_pos hn k)
    have Hn := Real.log_le_log (show (0:ℝ)<phiAt n k by exact_mod_cast phiAt_pos hn k)
      (show (phiAt n k:ℝ)≤n by exact_mod_cast phiAt_le n k)
    have HU : ((phiAt n k).primeFactors.card:ℝ) ≤ Real.log n/Real.log 2 := by
      apply (le_div_iff₀ h₂).mpr
      rw [mul_comm]
      exact H.trans Hn
    calc
      _ ≤ Real.log n/Real.log 2 := HU
      _ ≤ 2*(Real.log n/Real.log 2) := by
        have H0 : 0 ≤ Real.log n/Real.log 2 := div_nonneg h_n h₂.le
        linarith only [H0]
      _ = _ := by ring
  · rw [← mul_div_assoc]
    apply (le_div_iff₀ hk).mpr
    have H := totient_late_queue_unconditional hn k
    convert H using 1 <;> ring

#print axioms totient_late_queue_min
end
end Pratt
