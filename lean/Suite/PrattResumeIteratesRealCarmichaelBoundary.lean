import Suite.PrattResumeIteratesAmbientFixedDyads
import Suite.PrattResumeIteratesOriginalRealEulerTypical

namespace Pratt
open Set Filter
open scoped Topology Classical
noncomputable section

theorem pratt_real_carmichael_boundary_from_fixed_seed (ε : ℝ) (he : 0<ε) :
    ∃ d : ℝ,0<d ∧ d≤1 ∧ ∀ᶠ V : ℝ in atTop, ∀ n k : ℕ,
      0<n → (k:ℝ)≤V → V<(k:ℝ)+1 →
      prattLcmUpTo ⌊Real.exp ((1-d)*V)⌋₊∣(groupCarmichael^[k]) n →
      ¬PrattExactNormalizedTripleFailure d V (prattEulerTargetProfile V k) (phiAt n k) →
      ¬PrattExactNormalizedTripleFailure ε V (prattEulerTargetProfile V k) ((groupCarmichael^[k]) n) := by
  obtain ⟨δ,hδ,H⟩:=pratt_profile_exact_source_normalization ε he pratt_mertens_exp_gamma_uniform_inputs
  let d := min (δ/2) 1
  have d0 : 0<d := lt_min (by positivity) zero_lt_one
  have d1 : d≤1 := min_le_right _ _
  have dδ : d≤δ/2 := min_le_left _ _
  refine ⟨d,d0,d1,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (Real.log 2/(δ/4))] with V norm V1 hG
  intro n k hn hk kv hL hF
  let a := prattEulerTargetProfile V k
  let m := (groupCarmichael^[k]) n
  have V0 : 0<V := by linarith
  obtain ⟨a0,a1⟩ : 0≤a ∧ a≤1 := pratt_euler_target_profile_range V0 k
  have m0 : 0<m := groupCarmichael_iterate_pos hn k
  have low : (a-δ)*V≤Real.log (prattLcmReach m:ℝ) := by
    by_cases da : δ≤a
    · have G : (2:ℝ)≤Real.exp ((δ/4)*V) := by
        rw [←Real.exp_log (by norm_num : (0:ℝ)<2)]
        exact Real.exp_le_exp.mpr (by linarith only [(div_le_iff₀ (by positivity : 0<δ/4)).mp hG])
      exact pratt_early_log_lower_of_literal_lcm V0 hδ da
        (show a-δ≤(1-d)-δ/4 by linarith only [a1,dδ,hδ]) G m0 hL
    · exact pratt_early_trivial_log_lower V0.le (le_of_not_ge da) m0
  have dφ : m∣phiAt n k := pratt_groupCarmichael_iterate_dvd_totient hn k
  have S : m.primeFactors⊆(phiAt n k).primeFactors := by
    intro p hp
    obtain ⟨hP,hD⟩:=Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hP,hD.1.trans dφ,(phiAt_pos hn k).ne'⟩
  have C : (m.primeFactors.card:ℝ)≤((phiAt n k).primeFactors.card:ℝ) :=
    by exact_mod_cast Finset.card_le_card S
  have Up : Real.log (1+(m.primeFactors.card:ℝ))≤(a+δ)*V := by
    have B := Real.log_le_log (by positivity : 0<1+(m.primeFactors.card:ℝ))
      (add_le_add_left C 1)
    have E : |Real.log (1+((phiAt n k).primeFactors.card:ℝ))/V-a|≤d := by
      apply le_of_not_gt
      exact fun E=>hF (Or.inr (Or.inl E))
    obtain ⟨_,hE⟩:=abs_le.mp E
    have L' := (div_le_iff₀ V0).mp (show Real.log (1+((phiAt n k).primeFactors.card:ℝ))/V≤a+d by linarith)
    exact B.trans (L'.trans (mul_le_mul_of_nonneg_right (by linarith only [hδ,dδ]) V0.le))
  have valid := norm a a0 a1 m m0 low Up
  exact fun h=>h.elim (not_lt_of_ge valid.1)
    (fun h=>h.elim (not_lt_of_ge valid.2.1) (not_lt_of_ge valid.2.2))

#print axioms pratt_real_carmichael_boundary_from_fixed_seed
end
end Pratt
