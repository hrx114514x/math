import Suite.PrattResumeEarlyMass
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Pratt
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 2800000

def prattEarlySeriesTerm (z σ : ℝ) (p : ℕ) : ℝ :=
  if p.Prime then prattFullEarlyMass z p/((p:ℝ)*Real.log p ^ σ) else 0

theorem pratt_early_series_term_nonneg (z σ : ℝ) (hz : 0≤z) (p : ℕ) :
    0≤prattEarlySeriesTerm z σ p := by
  unfold prattEarlySeriesTerm
  split_ifs with h
  · exact div_nonneg (pratt_early_mass_nonneg z hz p p)
      (mul_nonneg (by positivity) (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast h.one_lt.le)) _))
  · exact le_rfl

/-- The final positive absorption step in the manuscript's series proof.
The displayed finite recurrence bound is an explicit analytic input,
not a proved consequence here of the progression/sieve hypothesis P. -/
theorem pratt_early_series_from_uniform_absorption (z σ C η : ℝ) (hz : 0≤z) (hη : 0<η)
    (hS : ∀ N : ℕ, let Z := ∑ p∈Finset.range N,prattEarlySeriesTerm z σ p
      Z≤C+(1-η)*Z) :
    Summable (prattEarlySeriesTerm z σ) ∧
      (∑' p : ℕ,prattEarlySeriesTerm z σ p)≤C/η := by
  have H (N : ℕ) : (∑ p∈Finset.range N,prattEarlySeriesTerm z σ p)≤C/η := by
    apply (le_div_iff₀ hη).mpr
    have HH := hS N
    dsimp only at HH
    nlinarith only [HH]
  have HS := summable_of_sum_range_le (pratt_early_series_term_nonneg z σ hz) H
  exact ⟨HS,HS.tsum_le_of_sum_range_le H⟩

/-- Remove the logarithmic weight on a finite cutoff, as needed for the
mean estimate in either sampling model. -/
theorem pratt_early_series_unweight (z σ : ℝ) (hz : 0≤z) (hσ : 0≤σ)
    (hSum : Summable (prattEarlySeriesTerm z σ)) (N : ℕ) (hN : 2≤N) :
    (∑ p∈(Finset.range (N+1)).filter Nat.Prime, prattFullEarlyMass z p/(p:ℝ))
      ≤ Real.log N ^ σ * (∑' p : ℕ,prattEarlySeriesTerm z σ p) := by
  classical
  let S := (Finset.range (N+1)).filter Nat.Prime
  have H (p : ℕ) (hp : p∈S) :
      prattFullEarlyMass z p/(p:ℝ)≤(Real.log N ^ σ)*prattEarlySeriesTerm z σ p := by
    obtain ⟨hpN,hpP⟩ := Finset.mem_filter.mp hp
    have hp2 : (1:ℝ)<p := by exact_mod_cast hpP.one_lt
    have hp0 : (0:ℝ)<p := by linarith
    have hlog : 0<Real.log p := Real.log_pos hp2
    have hlogN : Real.log p≤Real.log N :=
      Real.log_le_log hp0 (by exact_mod_cast (show p≤N from Nat.le_of_lt_succ (Finset.mem_range.mp hpN)))
    have hW := Real.rpow_le_rpow hlog.le hlogN hσ
    have hPos : 0<Real.log p ^ σ := Real.rpow_pos_of_pos hlog _
    have hq : 0≤prattEarlySeriesTerm z σ p := pratt_early_series_term_nonneg z σ hz p
    have hEq : prattFullEarlyMass z p/(p:ℝ)=Real.log p ^ σ * prattEarlySeriesTerm z σ p := by
      rw [prattEarlySeriesTerm,if_pos hpP]
      field_simp [hp0.ne',hPos.ne'] <;> ring
    exact hEq.le.trans (mul_le_mul_of_nonneg_right hW hq)
  calc
    _ ≤ ∑ p∈S, Real.log N ^ σ * prattEarlySeriesTerm z σ p := Finset.sum_le_sum H
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hSum.sum_le_tsum S (fun p _=>pratt_early_series_term_nonneg z σ hz p))
        (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1≤N by omega))) _)

#print axioms pratt_early_series_from_uniform_absorption
#print axioms pratt_early_series_unweight
end
end Pratt
