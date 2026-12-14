import Suite.PrattResumeWeightedBandCorrection

namespace Pratt
open scoped BigOperators
noncomputable section

/-- Dimension k converts the true sifted Euler product to the kth power
    of the one-root product, without asymptotic or coprimality estimates. -/
theorem pratt_euler_weight_le_power (S : Finset ℕ) (k : ℕ)
    (hp : ∀ p∈S,0<p ∧ k≤p) :
    (∏ p ∈ S, (1-(k:ℝ)/(p:ℝ))) ≤ (∏ p ∈ S,(1-1/(p:ℝ)))^k := by
  rw [←Finset.prod_pow]
  apply Finset.prod_le_prod
  · intro p hm
    have pp : (0:ℝ)<p := by exact_mod_cast (hp p hm).1
    exact sub_nonneg.mpr ((div_le_iff₀ pp).mpr (by
      simpa only [one_mul] using (show (k:ℝ)≤(p:ℝ) by exact_mod_cast (hp p hm).2)))
  · intro p hm
    have pp : (0:ℝ)<p := by exact_mod_cast (hp p hm).1
    have p1 : (1:ℝ)≤p := by exact_mod_cast (hp p hm).1
    have Hx : 1/(p:ℝ)≤1 := (div_le_iff₀ pp).mpr (by simpa only [one_mul] using p1)
    have H := one_add_mul_le_pow (show (-2:ℝ)≤ -(1/(p:ℝ)) by linarith) k
    simpa only [← sub_eq_add_neg,mul_neg,mul_one_div] using H

#print axioms pratt_euler_weight_le_power
end
end Pratt
