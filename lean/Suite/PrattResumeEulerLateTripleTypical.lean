import Suite.PrattResumeEulerLateJointEnvelopes
import Suite.PrattResumeIteratesOriginalNormalizedProfile

namespace Pratt
open scoped BigOperators Topology
open Filter Classical
noncomputable section
set_option maxHeartbeats 5000000

def prattEulerLateTripleErrors (primeOnly : Bool) (M : ℕ) (ε : ℝ) : Finset ℕ :=
  let T := Real.log (Real.log (M:ℝ))
  (prattLateInputDyad primeOnly M).filter (fun n=>∃ k : ℕ, T<(k:ℝ) ∧
    let a := prattEulerTargetProfile T k
    ε < |Real.log (prattLcmReach (phiAt n k):ℝ)/T-a| ∨
    ε < |Real.log (1+((phiAt n k).primeFactors.card:ℝ))/T-a| ∨
    ε < |(phiAt n k:ℝ)/(Real.exp Real.eulerMascheroniConstant*T*(phiAt n (k+1):ℝ))-a|)

/-- Original late half in both finite dyad models. This uses the
existing exact Euler–Mascheroni normalization and piecewise profile.
Only the simultaneous source stripe seed and the asymptotic Mertens
constant are hypotheses. -/
theorem pratt_euler_late_triple_typical (primeOnly : Bool)
    (hM : ∀ η : ℝ, 0<η → ∀ᶠ t : ℝ in atTop,
      |prattProfileEulerProduct ⌊Real.exp t⌋₊ / t - Real.exp Real.eulerMascheroniConstant|≤η)
    (hSeed : ∀ δ : ℝ,0<δ→Tendsto (fun M : ℕ=>
      (((prattLateInputDyad primeOnly M).filter (fun n=>
        ¬PrattEulerLateStripeSeed n (2*M) (Real.log (Real.log (M:ℝ))) δ)).card:ℝ)/
        ((prattLateInputDyad primeOnly M).card:ℝ)) atTop (𝓝 0))
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun M : ℕ=>((prattEulerLateTripleErrors primeOnly M ε).card:ℝ)/
      ((prattLateInputDyad primeOnly M).card:ℝ)) atTop (𝓝 0) := by
  obtain ⟨δ,hδ,H⟩ := pratt_profile_exact_source_normalization ε hε hM
  have HB := pratt_euler_late_two_envelopes_typical primeOnly δ hδ (hSeed δ hδ)
  have hNat : Tendsto (fun M : ℕ=>(M:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hT := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hNat)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds HB
    (Eventually.of_forall (fun _=>by positivity))
  filter_upwards [hT.eventually H,hT.eventually_ge_atTop (1:ℝ)] with M hH hT1
  let T := Real.log (Real.log (M:ℝ))
  have hT0 : 0<T := (by norm_num : (0:ℝ)<1).trans_le hT1
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hDn,k,hk,hBad⟩ := Finset.mem_filter.mp hn
  by_contra! Hnone
  have hnpos : 0<n := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hDn).1).1
  have hn_lcm : T*(prattLateEulerProfile T k-δ)≤Real.log (prattLcmReach (phiAt n k):ℝ) := by
    apply le_of_not_gt
    intro h
    exact Hnone (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hDn,k,hk,h⟩))
  have hn_omega : Real.log (1+((phiAt n k).primeFactors.card:ℝ))≤T*(prattLateEulerProfile T k+δ) := by
    apply le_of_not_gt
    intro h
    exact Hnone (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hDn,k,hk,h⟩))
  let a := prattEulerTargetProfile T k
  have hLate : a=prattLateEulerProfile T k := if_neg (not_le.mpr hk)
  obtain ⟨ha,ha1⟩ := pratt_euler_target_profile_range hT0 k
  have Hres := hH a ha ha1 (phiAt n k) (phiAt_pos hnpos k)
    (by simpa only [hLate,mul_comm T] using hn_lcm) (by simpa only [hLate,mul_comm T] using hn_omega)
  rcases hBad with h|h|h
  · exact not_lt_of_ge Hres.1 h
  · exact not_lt_of_ge Hres.2.1 h
  · exact not_lt_of_ge (by simpa only [phiAt_step] using Hres.2.2) h

#print axioms pratt_euler_late_triple_typical
end
end Pratt
