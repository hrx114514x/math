import Suite.PrattResumeIteratesTotientExtremalEnvelope

namespace Pratt
noncomputable section

theorem pratt_profile_prime_cut_subset_of_lcm {m Y : ℕ} (hm : 0<m)
    (h : Y≤prattLcmReach m) : prattProfilePrimeCut Y⊆m.primeFactors := by
  classical
  have D := (pratt_lcm_up_to_dvd_iff Y m).mp ((pratt_lcm_reach_iff hm Y).mp h)
  intro p hp
  obtain ⟨hI,hP⟩ := Finset.mem_filter.mp hp
  have h2 := Finset.mem_Icc.mp hI
  exact Nat.mem_primeFactors.mpr ⟨hP,D p (by omega) h2.2,hm.ne'⟩

/-- The two lower envelopes of the original simultaneous divisibility
profile, evaluated on the same genuine integer m. -/
theorem pratt_profile_below_lcm_envelopes {m Y : ℕ} (hm : 0<m) (h : Y≤prattLcmReach m) :
    (prattProfilePrimeCut Y).card≤m.primeFactors.card ∧
      prattProfileEulerProduct Y≤(m:ℝ)/(m.totient:ℝ) := by
  have H:=pratt_profile_prime_cut_subset_of_lcm hm h
  exact ⟨Finset.card_le_card H,pratt_profile_totient_lower_from_small_prime_coverage m Y hm H⟩

/-- Conversely, a cutoff with strictly more primes than the actual
factor count bounds b(m) and the totient ratio simultaneously.
No asymptotic statement about the size of that prime cutoff is used. -/
theorem pratt_profile_above_prime_count_envelopes {m Y : ℕ} (hm : 0<m)
    (hY : 2≤Y) (h : m.primeFactors.card<(prattProfilePrimeCut Y).card) :
    prattLcmReach m<Y ∧ (m:ℝ)/(m.totient:ℝ)≤prattProfileEulerProduct Y := by
  refine ⟨?_,pratt_profile_totient_upper_from_prime_count m Y hm hY h.le⟩
  by_contra! H
  have q := (pratt_profile_below_lcm_envelopes hm H).1
  omega

/-- The same deterministic comparison applies to λ and φ in either
model: it is only about the attained actual positive integer. -/
theorem pratt_profile_actual_euler_squeeze {n k Y Z : ℕ} (hn : 0<n)
    (hZ : 2≤Z) (small : Y≤prattLcmReach (phiAt n k))
    (large : (phiAt n k).primeFactors.card<(prattProfilePrimeCut Z).card) :
    prattProfileEulerProduct Y≤(phiAt n k:ℝ)/((phiAt n k).totient:ℝ) ∧
      (phiAt n k:ℝ)/((phiAt n k).totient:ℝ)≤prattProfileEulerProduct Z := by
  have h : 0<phiAt n k := phiAt_pos hn _
  exact ⟨(pratt_profile_below_lcm_envelopes h small).2,
    (pratt_profile_above_prime_count_envelopes h hZ large).2⟩

#print axioms pratt_profile_below_lcm_envelopes
#print axioms pratt_profile_above_prime_count_envelopes
#print axioms pratt_profile_actual_euler_squeeze
end
end Pratt
