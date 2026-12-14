import Suite.PrattV40QuantitativeExcess
import Suite.PrattV40QuantitativeContinuationCutoff

namespace QuantitativePratt
open scoped BigOperators
open Classical
noncomputable section

theorem highPrimeCost_le_log_word (c : ℝ) (m : ℕ) :
    highPrimeCost c m ≤ Real.log (m:ℝ) := by
  rw [Real.log_nat_eq_sum_factorization m,Finsupp.sum,Nat.support_factorization]
  unfold highPrimeCost
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro p hp _
  exact mul_nonneg (by positivity) (Real.log_nonneg (by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le))

theorem highPrimeCost_pos_forces_log (c A : ℝ) (hc : 0 < c)
    (hA : 2*A ≤ Real.log c) (m : ℕ) (h : 0 < highPrimeCost c m) :
    2*A ≤ Real.log (m:ℝ) := by
  let S := m.primeFactors.filter (fun p : ℕ => c < (p:ℝ))
  have hn : S.Nonempty := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    change 0 < ∑ p ∈ S, (m.factorization p:ℝ)*Real.log p at h
    simp [he] at h
  obtain ⟨p,hp⟩ := hn
  obtain ⟨hp,hc'⟩ := Finset.mem_filter.mp hp
  have hp' : (p:ℝ) ≤ m := by exact_mod_cast Nat.le_of_mem_primeFactors hp
  exact hA.trans ((Real.log_lt_log hc hc').le.trans (Real.log_le_log (hc.trans hc') hp'))

/-- §6 upper window tests on the exact multiplier logs and their
large-factor cost, derived from only the true truncation excess. -/
theorem actual_excess_yields_multi_window_upper {ι : Type*}
    (W : Finset ι) (m : ι → ℕ) (base A B E : ℝ)
    (hb : 0 < base) (hA : 2*A ≤ Real.log base)
    (hAB : A ≤ B) (hEA : E < B-A)
    (hbudget : (∑ i ∈ W, (min (Real.log (m i:ℝ)) B - min (Real.log (m i:ℝ)) A)) ≤ E) :
    (∑ i ∈ W, Real.log (m i:ℝ)) ≤ (W.card:ℝ)*A+E ∧
      (∑ i ∈ W, highPrimeCost base (m i)) ≤ 2*E :=
  window_cost_of_excess W (fun i => Real.log (m i:ℝ)) (fun i => highPrimeCost base (m i))
    A B E hAB hEA (fun i _ => highPrimeCost_le_log_word base (m i))
    (fun i _ h => highPrimeCost_pos_forces_log base A hb hA (m i) h) hbudget

theorem actual_excess_threshold_from_previous_scale (v A : ℝ) (hA : 0 < A)
    (hv : Real.exp (10*A) ≤ v) :
    0 < Real.sqrt v ∧ 2*A ≤ Real.log (Real.sqrt v) := by
  have hv0 : 0 < v := (Real.exp_pos _).trans_le hv
  have hh := Real.log_le_log (Real.exp_pos _) hv
  rw [Real.log_exp] at hh
  refine ⟨Real.sqrt_pos.2 hv0,?_⟩
  rw [Real.log_sqrt hv0.le]
  linarith

#print axioms actual_excess_yields_multi_window_upper
#print axioms actual_excess_threshold_from_previous_scale
end
end QuantitativePratt

