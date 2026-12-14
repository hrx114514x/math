import Suite.PrattResumePrimeDyadElementaryLogMass
import Suite.PrattResumeHeightActualDyads

namespace Pratt
open Filter
open scoped Topology BigOperators
noncomputable section

theorem pratt_prime_dyad_log_mass_046 :
    ∀ᶠ n : ℕ in atTop, (23/50:ℝ)*(n:ℝ)≤
      ∑ p∈prattSparsePrimeDyad n, Real.log (p:ℝ) := by
  have B : (23/50:ℝ)≤Real.log 4/3-1/1000 := by
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_two_gt_d9]
  filter_upwards [pratt_prime_dyad_log_mass_elementary (1/1000) (by norm_num)] with n h
  exact (mul_le_mul_of_nonneg_right B (Nat.cast_nonneg n)).trans h

#print axioms pratt_prime_dyad_log_mass_046
end
end Pratt
