import Suite.PrattResumeEarlyRetainedPrimeRows
import Suite.PrattResumeEarlyCanonicalDyadFacts
import Mathlib.Analysis.PSeries

namespace Pratt
open Filter Set Classical
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

theorem pratt_early_retained_geometric_finite (ρ w : ℝ) (hρ : 0<ρ)
    (hw : 1≤w) (hW : w^(-ρ)≤1/2) (S : Finset ℕ) (hS : ∀ j∈S,0<j) :
    (∑ j∈S,(w^(-ρ))^j)≤2*w^(-ρ) := by
  let r := w^(-ρ)
  have hr : 0≤r := Real.rpow_nonneg (zero_le_one.trans hw) _
  have hr' : r<1 := lt_of_le_of_lt hW (by norm_num)
  let T := S.image (fun j=>j-1)
  have hT : (∑ j∈S,r^j)=r*∑ j∈T,r^j := by
    rw [Finset.mul_sum,Finset.sum_image]
    · exact Finset.sum_congr rfl (fun j hj=>by
        rw [←pow_succ']; congr 1; have := hS j hj; omega)
    · intro x hx y hy h
      have := hS x hx
      have := hS y hy
      omega
  rw [hT]
  have hUpper := (summable_geometric_of_lt_one hr hr').sum_le_tsum T (fun n _=>pow_nonneg hr n)
  rw [tsum_geometric_of_lt_one hr hr'] at hUpper
  have h2 : (1-r)⁻¹≤2 := (inv_le_comm₀ (by linarith only [hr']) (by norm_num)).mpr (by linarith only [hW])
  exact (mul_le_mul_of_nonneg_left (hUpper.trans h2) hr).trans_eq (by ring)

theorem pratt_early_retained_dyad_budget_summable (ρ : ℝ) (hρ : 0<ρ) :
    Summable (fun i : ℕ => (prattEarlyDyadLog i)^(-1-ρ)) := by
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have h : Summable (fun i : ℕ => (i:ℝ)^(-1-ρ)) := Real.summable_nat_rpow.mpr (by linarith)
  convert h.mul_right ((Real.log 2)^(-1-ρ)) using 1
  funext i
  rw [pratt_early_log_power_dyad,Real.mul_rpow (by positivity) hlog.le]

theorem pratt_early_retained_dyad_scalar_tail (ρ C : ℝ) (hρ : 0<ρ) :
    Tendsto (fun n : ℕ=>∑' i : ℕ, C*(prattEarlyDyadLog (n+i))^(-1-ρ)) atTop (𝓝 0) := by
  let f := fun i : ℕ=>C*(prattEarlyDyadLog i)^(-1-ρ)
  have hF : Summable f := (pratt_early_retained_dyad_budget_summable ρ hρ).mul_left C
  have hE (n : ℕ) : (∑' i : ℕ,f (n+i))=(∑' i : ℕ,f i)-∑ i∈Finset.range n,f i := by
    have H := hF.sum_add_tsum_nat_add n
    simp only [Nat.add_comm n] at *
    linarith
  change Tendsto (fun n : ℕ=>∑' i : ℕ,f (n+i)) atTop (𝓝 0)
  simp_rw [hE]
  simpa using (tendsto_const_nhds (x:=(∑' i : ℕ,f i))).sub hF.hasSum.tendsto_sum_nat

#print axioms pratt_early_retained_geometric_finite
#print axioms pratt_early_retained_dyad_scalar_tail
end
end Pratt
