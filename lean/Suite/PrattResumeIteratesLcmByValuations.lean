import Suite.PrattResumeIteratesLcmBridge
import Suite.PrattV14CarmichaelPersistence

namespace Pratt
set_option maxHeartbeats 1300000

theorem pratt_lcm_from_prime_power_valuations (m d : ℕ) (hm : 0<m)
    (h : ∀ q a : ℕ, q.Prime → 0<a → q^a≤d → a≤m.factorization q) :
    prattLcmUpTo d∣m := by
  apply (pratt_lcm_up_to_dvd_iff _ _).mpr
  intro x hx hxD
  apply (Nat.factorization_le_iff_dvd (by omega : x≠0) hm.ne').mp
  intro q
  by_cases hq0 : x.factorization q=0
  · simp [hq0]
  · have hq : q.Prime := Nat.prime_of_mem_primeFactors
      (by rwa [←Nat.support_factorization,Finsupp.mem_support_iff] : q∈x.primeFactors)
    have hd : q^x.factorization q∣x :=
      (hq.pow_dvd_iff_le_factorization (by omega : x≠0)).mpr le_rfl
    exact h q _ hq (by omega) ((Nat.le_of_dvd hx hd).trans hxD)

/-- For the original permanent late divisibility estimate, the actual
initial integers have a common high valuation seed, not independent
events by q. The one-per-step Euler loss leaves the full target lcm. -/
theorem pratt_lcm_at_late_euler_of_seed (n k₀ k d : ℕ) (hn : 0<n)
    (h : ∀ q a : ℕ, q.Prime → 0<a → q^a≤d →
      a+k≤(phiAt n k₀).factorization q) :
    prattLcmUpTo d∣phiAt n (k+k₀) := by
  have H := phiAt_pos hn k₀
  apply pratt_lcm_from_prime_power_valuations _ _ (phiAt_pos hn _)
  intro q a hq ha hd
  have hSeed := h q a hq ha hd
  have hPres := iterate_valuation_lower H k q
  have he : phiAt n (k+k₀)=(Nat.totient^[k]) (phiAt n k₀) := by
    exact Function.iterate_add_apply _ _ _ _
  rw [he]
  omega

/-- Under the corresponding supplied λ seeds, use the true asymmetric
valuation loss (2 at q=2, 1 otherwise), not Euler's additive queue. -/
theorem pratt_lcm_at_late_carmichael_of_seed (n k₀ k d : ℕ) (hn : 0<n)
    (h : ∀ q a : ℕ, q.Prime → 0<a → q^a≤d →
      a+k*carValuationLoss q≤((groupCarmichael^[k₀]) n).factorization q) :
    prattLcmUpTo d∣(groupCarmichael^[k+k₀]) n := by
  have H := groupCarmichael_iterate_pos hn k₀
  apply pratt_lcm_from_prime_power_valuations _ _ (groupCarmichael_iterate_pos hn _)
  intro q a hq ha hd
  have hSeed := h q a hq ha hd
  have hPres := iterate_groupCarmichael_valuation_lower H k q
  rw [Function.iterate_add_apply]
  omega

#print axioms pratt_lcm_at_late_euler_of_seed
#print axioms pratt_lcm_at_late_carmichael_of_seed
end Pratt
