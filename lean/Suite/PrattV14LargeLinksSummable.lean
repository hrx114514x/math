import Suite.PrattV14LargeLinksLogTail
import Suite.PrattV14LargeLinksPowerTail

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000

theorem pratt_power_tail_tsum (u a : ℝ) (hu : 0<u) (ha : 0<a) (k : ℕ) (hk : 0<k) :
    let f (j : ℕ) := u^k/(u+((j+1:ℕ):ℝ)*a)^(k+1)
    Summable f ∧ (∑' j,f j) ≤ 1/((k:ℝ)*a) := by
  dsimp
  have hn (j : ℕ) : 0≤u^k/(u+((j+1:ℕ):ℝ)*a)^(k+1) := by positivity
  exact ⟨summable_of_sum_range_le hn (fun N=>pratt_power_tail_bound u a hu ha k N hk),
    Real.tsum_le_of_sum_range_le hn (fun N=>pratt_power_tail_bound u a hu ha k N hk)⟩

theorem pratt_log_tail_tsum (u x a : ℝ) (hu : 0<u) (hx : u≤x) (ha : 0<a) :
    let f (j : ℕ) := 1/((x+((j+1:ℕ):ℝ)*a)*(1+Real.log ((x+((j+1:ℕ):ℝ)*a)/u))^2)
    Summable f ∧ (∑' j,f j) ≤ largeLinkLogPotential u x/a := by
  dsimp
  have px : 0<x := hu.trans_le hx
  have hnonneg (N : ℕ) : 0≤largeLinkLogPotential u (x+(N:ℝ)*a) := by
    have H : 1 ≤ (x+(N:ℝ)*a)/u :=
      (le_div_iff₀ hu).mpr (by simp only [one_mul]; linarith [show 0≤(N:ℝ)*a by positivity])
    have Hlog := Real.log_nonneg H
    unfold largeLinkLogPotential
    positivity
  have hn (j : ℕ) : 0≤1/((x+((j+1:ℕ):ℝ)*a)*(1+Real.log ((x+((j+1:ℕ):ℝ)*a)/u))^2) := by positivity
  have hs (N : ℕ) : (∑ j∈Finset.range N,
      1/((x+((j+1:ℕ):ℝ)*a)*(1+Real.log ((x+((j+1:ℕ):ℝ)*a)/u))^2))
        ≤ largeLinkLogPotential u x/a := by
    apply (le_div_iff₀ ha).mpr
    rw [mul_comm]
    exact (pratt_log_tail_finite u x a hu hx ha N).trans (sub_le_self _ (hnonneg N))
  exact ⟨summable_of_sum_range_le hn hs,Real.tsum_le_of_sum_range_le hn hs⟩

#print axioms pratt_power_tail_tsum
#print axioms pratt_log_tail_tsum
end
end Pratt
