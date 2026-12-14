import Suite.PrattResumeEarlyIntegerMean
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Pratt
open Filter
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 3000000

def prattEarlyIntegerHeavy (z r : ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun j=>Real.log (N:ℝ)^r<prattEarlySum z (j+1))

/-- Conditional integer version of the first assertion after (229).
Only supplied summability is used; this does not discharge the sieve. -/
theorem pratt_early_integer_typical_single (z σ r : ℝ) (hz : 0≤z)
    (hσ : 0≤σ) (hr : σ<r) (hS : Summable (prattEarlySeriesTerm z σ)) :
    Tendsto (fun N : ℕ=>((prattEarlyIntegerHeavy z r N).card:ℝ)/(N:ℝ)) atTop (𝓝 0) := by
  let C := ∑' p : ℕ,prattEarlySeriesTerm z σ p
  have hNat : Tendsto (fun N : ℕ=>(N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL := Real.tendsto_log_atTop.comp hNat
  have hr' : 0<r-σ := sub_pos.mpr hr
  have H := (tendsto_rpow_neg_atTop hr').comp hL
  have H' : Tendsto (fun N : ℕ=>C*(Real.log (N:ℝ))^(σ-r)) atTop (𝓝 0) := by
    have K := tendsto_const_nhds (x:=C) |>.mul H
    simpa only [mul_zero,Function.comp_apply,neg_sub] using K
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H'
  · exact Eventually.of_forall fun N=>by positivity
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with N hN
    have hLog : 0<Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1<N by omega))
    have hR := pratt_early_integer_bad_proportion z σ (Real.log (N:ℝ)^r) N hN hz hσ
      (Real.rpow_pos_of_pos hLog _) hS
    change ((prattEarlyIntegerHeavy z r N).card:ℝ)/(N:ℝ)≤_
    apply hR.trans_eq
    rw [Real.rpow_sub hLog]
    ring

def prattEarlyIntegerHighErrors (ε : ℝ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter (fun j=>
    let T := Real.log (Real.log (N:ℝ))
    ∃ k : ℕ, (k:ℝ)≤T ∧
      (T*(prattEarlyEulerProfile ((k:ℝ)/T)+ε)<Real.log (1+(((Nat.totient^[k]) (j+1)).primeFactors.card:ℝ)) ∨
       T*(prattEarlyEulerProfile ((k:ℝ)/T)+ε)<Real.log (1+(((groupCarmichael^[k]) (j+1)).primeFactors.card:ℝ))))

/-- Uniform early upper bound in the exact shifted-range integer model,
conditional on series summability for rewards z∈(0,1), σ>z. This is not
an unconditional conclusion of the supplied progression hypothesis. -/
theorem pratt_early_integer_profile_conditional (ε : ℝ) (he : 0<ε)
    (hSeries : ∀ z∈Set.Ioo (0:ℝ) 1,∀ σ : ℝ,z<σ→Summable (prattEarlySeriesTerm z σ)) :
    Tendsto (fun N : ℕ=>((prattEarlyIntegerHighErrors ε N).card:ℝ)/(N:ℝ)) atTop (𝓝 0) := by
  classical
  obtain ⟨Z,hZ,hNet⟩ := pratt_early_upper_from_reward_net ε he
  let b (z : ℝ) (N : ℕ) := prattEarlyIntegerHeavy z (z+ε/3) N
  let f (N : ℕ) := ∑ z∈Z,((b z N).card:ℝ)/(N:ℝ)
  have hF : Tendsto f atTop (𝓝 0) := by
    have H (z : ℝ) (hz : z∈Z) :
        Tendsto (fun N : ℕ=>((b z N).card:ℝ)/(N:ℝ)) atTop (𝓝 0) := by
      obtain ⟨hz0,hz1⟩ := hZ z hz
      exact pratt_early_integer_typical_single z (z+ε/6) (z+ε/3) hz0.le (by linarith)
        (by linarith) (hSeries z ⟨hz0,hz1⟩ _ (by linarith))
    have R := tendsto_finset_sum Z H
    simpa only [Finset.sum_const_zero] using R
  have hNat : Tendsto (fun N : ℕ=>(N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL := Real.tendsto_log_atTop.comp hNat
  have hT := Real.tendsto_log_atTop.comp hL
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hF
  · exact Eventually.of_forall fun N=>by positivity
  · filter_upwards [eventually_ge_atTop (2:ℕ),
      hT.eventually_ge_atTop (1+Real.log 2/(ε/3))] with N hN hBig
    let T := Real.log (Real.log (N:ℝ))
    change 1+Real.log 2/(ε/3)≤T at hBig
    have hL0 : 0<Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1<N by omega))
    have hCut : Real.log 2≤T*(ε/3) := by
      have H := (div_le_iff₀ (show 0<ε/3 by linarith)).mp
        (show Real.log 2/(ε/3)≤T by linarith)
      exact H
    have hT0 : 0<T := by linarith [div_nonneg (Real.log_nonneg (by norm_num : (1:ℝ)≤2)) (show 0≤ε/3 by linarith)]
    have hSub : prattEarlyIntegerHighErrors ε N⊆Z.biUnion (fun z=>b z N) := by
      intro j hj
      unfold prattEarlyIntegerHighErrors at hj
      obtain ⟨hRange,k,hk,hBad⟩ := Finset.mem_filter.mp hj
      by_contra h
      have hGood (z : ℝ) (hz : z∈Z) : prattEarlySum z (j+1)≤Real.exp (T*(z+ε/3)) := by
        have H : j∉b z N := fun H=>h (Finset.mem_biUnion.mpr ⟨z,hz,H⟩)
        change j∉ (Finset.range N).filter (fun j=>Real.log (N:ℝ)^(z+ε/3)<prattEarlySum z (j+1)) at H
        have H' : prattEarlySum z (j+1)≤Real.log (N:ℝ)^(z+ε/3) :=
          le_of_not_gt (fun J=>H (Finset.mem_filter.mpr ⟨hRange,J⟩))
        exact H'.trans_eq (by rw [Real.rpow_def_of_pos hL0])
      obtain ⟨hE,hC⟩ := hNet T (j+1) hT0 (by omega) hCut hGood k hk
      rcases hBad with hBad|hBad
      · exact (not_lt_of_ge hE) hBad
      · exact (not_lt_of_ge hC) hBad
    have H := (Finset.card_le_card hSub).trans
      (Finset.card_biUnion_le (s:=Z) (t:=fun z=>b z N))
    unfold f
    rw [← Finset.sum_div,← Nat.cast_sum]
    exact div_le_div_of_nonneg_right (by exact_mod_cast H) (by positivity)

#print axioms pratt_early_integer_typical_single
#print axioms pratt_early_integer_profile_conditional
end
end Pratt
