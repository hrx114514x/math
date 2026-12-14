import Suite.PrattResumeIteratesSeedEarlyTypical
import Suite.PrattResumeIteratesEarlyUpperJoint
import Suite.PrattResumeEulerLateGammaTypical

namespace Pratt
open Set Filter
open scoped Classical Topology BigOperators
noncomputable section

def PrattExactNormalizedTripleFailure (ε T a : ℝ) (m : ℕ) : Prop :=
  ε < |Real.log (prattLcmReach m:ℝ)/T-a| ∨
  ε < |Real.log (1+(m.primeFactors.card:ℝ))/T-a| ∨
  ε < |(m:ℝ)/(Real.exp Real.eulerMascheroniConstant*T*(m.totient:ℝ))-a|

def prattEarlyExactTripleErrors (primeOnly : Bool) (M : ℕ) (ε : ℝ) : Finset ℕ :=
  let T := Real.log (Real.log (M:ℝ))
  (prattLateInputDyad primeOnly M).filter (fun n=>∃ k : ℕ, 0<k ∧ (k:ℝ)≤T ∧
    let a := prattEarlyEulerProfile ((k:ℝ)/T)
    PrattExactNormalizedTripleFailure ε T a (phiAt n k) ∨
    PrattExactNormalizedTripleFailure ε T a ((groupCarmichael^[k]) n))

def PrattEarlyStripeInputs (primeOnly : Bool) : Prop :=
  ∀ ε : ℝ,0<ε→∀ m : prattEarlyActiveProfiles ε, ∃ U : Set ℝ,IsOpen U ∧ m.1∈U ∧
    Tendsto (fun M : ℕ=>
      ((prattEarlyLocalSeedErrors primeOnly M (prattEarlyEulerProfile m.1-ε/2) U).card:ℝ)/
        ((prattLateInputDyad primeOnly M).card:ℝ)) atTop (𝓝 0)

def PrattLateStripeInputs (primeOnly : Bool) : Prop :=
  ∀ δ : ℝ,0<δ→Tendsto (fun M : ℕ=>
    (((prattLateInputDyad primeOnly M).filter (fun n=>
      ¬PrattEulerLateStripeSeed n (2*M) (Real.log (Real.log (M:ℝ))) δ)).card:ℝ)/
      ((prattLateInputDyad primeOnly M).card:ℝ)) atTop (𝓝 0)

private theorem pratt_fraction_union_limit (P A B : ℕ→Finset ℕ)
    (hA : Tendsto (fun M : ℕ=>((A M).card:ℝ)/((P M).card:ℝ)) atTop (𝓝 0))
    (hB : Tendsto (fun M : ℕ=>((B M).card:ℝ)/((P M).card:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun M=>((A M∪B M).card:ℝ)/((P M).card:ℝ)) atTop (𝓝 0) := by
  have S := hA.add hB
  rw [zero_add] at S
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds S
    (Eventually.of_forall (fun _=>by positivity))
  filter_upwards with M
  change ((A M∪B M).card:ℝ)/((P M).card:ℝ)≤
    ((A M).card:ℝ)/((P M).card:ℝ)+((B M).card:ℝ)/((P M).card:ℝ)
  rw [←add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_union_le (A M) (B M)) (by positivity)

theorem pratt_iterates_early_exact_triples_typical (primeOnly : Bool) (ε : ℝ) (he : 0<ε)
    (hSeries : PrattEarlySourceSeries) (hInput : primeOnly=true→PrattEarlyResidueDyadInput)
    (hSeeds : PrattEarlyStripeInputs primeOnly) :
    Tendsto (fun M : ℕ=>((prattEarlyExactTripleErrors primeOnly M ε).card:ℝ)/
      ((prattLateInputDyad primeOnly M).card:ℝ)) atTop (𝓝 0) := by
  obtain ⟨δ,hd,H⟩ := pratt_profile_exact_source_normalization ε he pratt_mertens_exp_gamma_uniform_inputs
  let P := prattLateInputDyad primeOnly
  let A (M : ℕ) := prattEarlyJointLcmErrors primeOnly M δ
  let B (M : ℕ) := prattEarlyJointOmegaErrors primeOnly M δ
  have hA := pratt_iterates_early_joint_lcm_from_local_seeds primeOnly δ hd (hSeeds δ hd)
  have hB := pratt_early_joint_omega_dyad_typical primeOnly δ hd hSeries hInput
  have S := pratt_fraction_union_limit P A B hA hB
  have TN : Tendsto (fun M : ℕ=>(M:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have TT := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp TN)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds S
    (Eventually.of_forall (fun _=>by positivity))
  filter_upwards [TT.eventually H,TT.eventually_gt_atTop (0:ℝ)] with M hM hT
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hDn,k,hk,hkT,bad⟩:=Finset.mem_filter.mp hn
  by_cases hx : n∈A M∪B M
  · exact hx
  exfalso
  have N : 0<n := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hDn).1).1
  let T := Real.log (Real.log (M:ℝ))
  let a := prattEarlyEulerProfile ((k:ℝ)/T)
  change 0<T at hT
  change (k:ℝ)≤T at hkT
  have aRange : 0≤a ∧ a≤1 := by
    simpa only [a,prattEulerTargetProfile,if_pos hkT] using pratt_euler_target_profile_range hT k
  have hLoPhi : (a-δ)*T≤Real.log (prattLcmReach (phiAt n k):ℝ) := by
    apply le_of_not_gt
    intro F
    exact hx (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hDn,k,hk,hkT,Or.inl F⟩))
  have hLoLam : (a-δ)*T≤Real.log (prattLcmReach ((groupCarmichael^[k]) n):ℝ) := by
    apply le_of_not_gt
    intro F
    exact hx (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hDn,k,hk,hkT,Or.inr F⟩))
  have hHiPhi : Real.log (1+((phiAt n k).primeFactors.card:ℝ))≤(a+δ)*T := by
    rw [mul_comm]
    apply le_of_not_gt
    intro F
    exact hx (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hDn,k,hk,hkT,Or.inl F⟩))
  have hHiLam : Real.log (1+(((groupCarmichael^[k]) n).primeFactors.card:ℝ))≤(a+δ)*T := by
    rw [mul_comm]
    apply le_of_not_gt
    intro F
    exact hx (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hDn,k,hk,hkT,Or.inr F⟩))
  have phiG := hM a aRange.1 aRange.2 _ (phiAt_pos N k) hLoPhi hHiPhi
  have lamG := hM a aRange.1 aRange.2 _ (groupCarmichael_iterate_pos N k) hLoLam hHiLam
  have e (m : ℕ) (H : |Real.log (prattLcmReach m:ℝ)/T-a|≤ε ∧
      |Real.log (1+(m.primeFactors.card:ℝ))/T-a|≤ε ∧
      |(m:ℝ)/(Real.exp Real.eulerMascheroniConstant*T*(m.totient:ℝ))-a|≤ε) :
      ¬PrattExactNormalizedTripleFailure ε T a m := by
    rintro (x|x|x)
    · exact not_lt_of_ge H.1 x
    · exact not_lt_of_ge H.2.1 x
    · exact not_lt_of_ge H.2.2 x
  exact bad.elim (e _ phiG) (e _ lamG)

/-- True source all-time normalized profile probability. In the early
window it also applies to the actual Carmichael iterates with the source
totient-normalized ratio. Late Carmichael is not asserted. The only
remaining inputs here are the genuine source analytic/progression and
stripe events; the Euler normalization is fully proved. -/
theorem pratt_iterates_original_joint_profile_typical (primeOnly : Bool) (ε : ℝ) (he : 0<ε)
    (hSeries : PrattEarlySourceSeries) (hInput : primeOnly=true→PrattEarlyResidueDyadInput)
    (hEarly : PrattEarlyStripeInputs primeOnly) (hLate : PrattLateStripeInputs primeOnly) :
    Tendsto (fun M : ℕ=>
      (((prattEarlyExactTripleErrors primeOnly M ε) ∪
        (prattEulerLateTripleErrors primeOnly M ε)).card:ℝ)/
      ((prattLateInputDyad primeOnly M).card:ℝ)) atTop (𝓝 0) :=
  pratt_fraction_union_limit (prattLateInputDyad primeOnly)
    (fun M=>prattEarlyExactTripleErrors primeOnly M ε)
    (fun M=>prattEulerLateTripleErrors primeOnly M ε)
    (pratt_iterates_early_exact_triples_typical primeOnly ε he hSeries hInput hEarly)
    (pratt_euler_late_triple_typical_from_stripes primeOnly hLate ε he)

#print axioms pratt_iterates_early_exact_triples_typical
#print axioms pratt_iterates_original_joint_profile_typical
end
end Pratt
