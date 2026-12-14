import Suite.PrattResumeEarlyLongGate

namespace Pratt
open Classical
open scoped BigOperators
noncomputable section

theorem pratt_early_actual_long_finite_le (σ : ℝ) (s0 : 0<σ)
    (q : ℕ) (qp : q.Prime) (M : Finset ℕ) :
    (∑ m∈M,prattEarlyActualLongTerm σ q m)≤prattEarlyActualLongRow σ q :=
  (pratt_early_actual_long_row_summable σ s0 q qp).1.sum_le_tsum M
    (fun m _=>pratt_early_actual_long_term_nonneg σ q m qp)

/-- Actual finite last-long-prefix charges on exceptional sources are
bounded by the convergent bad-source series uniformly in truncations. -/
theorem pratt_early_actual_long_bad_finite_charge (z σ : ℝ)
    (z0 : 0≤z) (s0 : 0<σ) (Good : ℕ→Prop)
    (S : Finset ℕ) (M : ℕ→Finset ℕ)
    (H : Summable (prattEarlyActualLongBadCost z σ Good)) :
    (∑ q∈S,if q.Prime ∧ ¬Good q then
      prattEarlySeriesTerm z σ q*(∑ m∈M q,prattEarlyActualLongTerm σ q m) else 0)≤
      ∑' q,prattEarlyActualLongBadCost z σ Good q := by
  refine (Finset.sum_le_sum (fun q (_ : q∈S)=>?_)).trans (H.sum_le_tsum S (fun q _=>?_))
  · unfold prattEarlyActualLongBadCost
    by_cases p : q.Prime∧¬Good q
    · simp only [if_pos p]
      exact mul_le_mul_of_nonneg_left (pratt_early_actual_long_finite_le σ s0 q p.1 (M q))
        (pratt_early_series_term_nonneg z σ z0 q)
    · simp [p]
  · unfold prattEarlyActualLongBadCost
    split_ifs with p
    · exact mul_nonneg (pratt_early_series_term_nonneg z σ z0 q)
        (pratt_early_actual_long_row_nonneg σ q p.1)
    · rfl

theorem pratt_early_actual_long_good_finite_charge (z σ ε : ℝ)
    (z0 : 0≤z) (s0 : 0<σ) (e0 : 0<ε) (Good : ℕ→Prop)
    (S : Finset ℕ) (M : ℕ→Finset ℕ)
    (H : ∀ q,Good q→q.Prime ∧ prattEarlyActualLongRow σ q≤1/σ+ε) :
    (∑ q∈S,if Good q then
      prattEarlySeriesTerm z σ q*(∑ m∈M q,prattEarlyActualLongTerm σ q m) else 0)≤
      (1/σ+ε)*(∑ q∈S,prattEarlySeriesTerm z σ q) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q _
  have h0 := pratt_early_series_term_nonneg z σ z0 q
  by_cases G : Good q
  · rw [if_pos G,mul_comm (1/σ+ε)]
    exact mul_le_mul_of_nonneg_left
      ((pratt_early_actual_long_finite_le σ s0 q (H q G).1 (M q)).trans (H q G).2) h0
  · rw [if_neg G]
    exact mul_nonneg (add_nonneg (div_nonneg (by norm_num) s0.le) e0.le) h0

#print axioms pratt_early_actual_long_bad_finite_charge
#print axioms pratt_early_actual_long_good_finite_charge
end
end Pratt
