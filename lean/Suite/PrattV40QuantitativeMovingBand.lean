import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace QuantitativePratt
open MeasureTheory Filter
open scoped BigOperators ENNReal Topology
noncomputable section

def bandPrimeCost (l u : ℝ) (m : ℕ) : ℝ :=
  ∑ p ∈ m.primeFactors.filter (fun p : ℕ => l < (p : ℝ) ∧ (p : ℝ) < u),
    (m.factorization p : ℝ) * Real.log p

theorem bandPrimeCost_le_log (l u : ℝ) (m : ℕ) : bandPrimeCost l u m ≤ Real.log m := by
  rw [Real.log_nat_eq_sum_factorization m, Finsupp.sum, Nat.support_factorization]
  unfold bandPrimeCost
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro p hp _
  exact mul_nonneg (by positivity) (Real.log_nonneg (by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le))

theorem bandPrimeCost_eq_zero_of_ge (l u : ℝ) (m : ℕ) (hm : (m : ℝ) ≤ l) :
    bandPrimeCost l u m = 0 := by
  unfold bandPrimeCost
  apply Finset.sum_eq_zero
  intro p hp
  have h := Finset.mem_filter.mp hp
  have hp' : (p : ℝ) ≤ m := by exact_mod_cast Nat.le_of_mem_primeFactors h.1
  exact False.elim ((not_lt_of_ge (hp'.trans hm)) h.2.1)

/-- The dominated-convergence step in the original infinite stationary
theorem, for the actual v_p(m) log p cost on the moving prime band. -/
theorem expected_moving_prime_band_tends_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (m : Ω → ℕ) (hm : Measurable m)
    (l u : ℕ → ℝ) (hl : Tendsto l atTop atTop)
    (hfin : (∫⁻ x, ENNReal.ofReal (Real.log (m x)) ∂μ) ≠ ∞) :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (bandPrimeCost (l n) (u n) (m x)) ∂μ)
      atTop (𝓝 0) := by
  have h := tendsto_lintegral_of_dominated_convergence
    (μ := μ) (F := fun n x => ENNReal.ofReal (bandPrimeCost (l n) (u n) (m x))) (f := fun _ => 0)
    (fun x => ENNReal.ofReal (Real.log (m x)))
    (fun n => (measurable_of_countable (fun k : ℕ => ENNReal.ofReal (bandPrimeCost (l n) (u n) k))).comp hm)
    (fun n => ae_of_all μ (fun x => ENNReal.ofReal_le_ofReal (bandPrimeCost_le_log (l n) (u n) (m x))))
    hfin (ae_of_all μ (fun x => by
      have hcut : ∀ᶠ n in atTop, (m x : ℝ) ≤ l n := (tendsto_atTop.1 hl) _
      have hEq : (fun n => ENNReal.ofReal (bandPrimeCost (l n) (u n) (m x))) =ᶠ[atTop] fun _ => 0 := by
        filter_upwards [hcut] with n hn
        rw [bandPrimeCost_eq_zero_of_ge (l n) (u n) (m x) hn, ENNReal.ofReal_zero]
      exact tendsto_const_nhds.congr' hEq.symm))
  simpa only [lintegral_zero] using h

#print axioms bandPrimeCost_le_log
#print axioms bandPrimeCost_eq_zero_of_ge
#print axioms expected_moving_prime_band_tends_zero
end
end QuantitativePratt
