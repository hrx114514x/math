import Suite.PrattResumeEarlyPrimeTypical
import Suite.PrattResumeEarlyUpperNet

namespace Pratt
open Filter
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 3600000

def prattEarlyPrimeProfileErrors (ε : ℝ) (N : ℕ) (P : Finset ℕ) : Finset ℕ := by
  classical
  let T := Real.log (Real.log (N:ℝ))
  exact P.filter (fun p=>∃ k : ℕ, (k:ℝ)≤T ∧
      (T*(prattEarlyEulerProfile ((k:ℝ)/T)+ε)<Real.log (1+(((Nat.totient^[k]) p).primeFactors.card:ℝ)) ∨
       T*(prattEarlyEulerProfile ((k:ℝ)/T)+ε)<Real.log (1+(((groupCarmichael^[k]) p).primeFactors.card:ℝ))))

/-- The exact common exceptional fraction in the prime model.
The series, prime sample size, omitted-root limit and final-step
progression counts are explicit hypotheses. -/
theorem pratt_early_prime_profile_conditional (ε : ℝ) (he : 0<ε)
    (P : ℕ→Finset ℕ) (hP : ∀ N,∀ p∈P N,p.Prime∧p≤N)
    (hSeries : ∀ z∈Set.Ioo (0:ℝ) 1,∀ σ : ℝ,z<σ→Summable (prattEarlySeriesTerm z σ))
    (hAnalytic : ∀ α∈Set.Ioo (0:ℝ) 1,∃ (C c : ℝ) (G : ℕ→Finset ℕ),
      0≤C∧0<c∧(∀ N,G N⊆P N) ∧
      (∀ᶠ N : ℕ in atTop, c*(N:ℝ)/Real.log (N:ℝ)≤((P N).card:ℝ)) ∧
      Tendsto (fun N : ℕ=>(((P N\G N).card:ℕ):ℝ)/((P N).card:ℝ)) atTop (𝓝 0) ∧
      (∀ᶠ N : ℕ in atTop,∀ q∈(Finset.range (N+1)).filter Nat.Prime,
        (((G N).filter (fun p=>q∈(p-1).primeFactors)).card:ℝ)≤
          (C*(N:ℝ)/(Real.log N ^ α))/(q:ℝ))) :
    Tendsto (fun N : ℕ=>((prattEarlyPrimeProfileErrors ε N (P N)).card:ℝ)/((P N).card:ℝ)) atTop (𝓝 0) := by
  classical
  let δ := min (ε/12) (1/2)
  let α := 1-δ
  have hδ : 0<δ := lt_min (by linarith) (by norm_num)
  have hδ' : δ≤ε/12 := min_le_left _ _
  have hα : α∈Set.Ioo (0:ℝ) 1 := by
    have J : δ≤1/2 := min_le_right _ _
    exact ⟨by unfold α; linarith,by unfold α; linarith⟩
  obtain ⟨C,c,G,hC,hc,hG,hSize,hOmit,hCnt⟩ := hAnalytic α hα
  obtain ⟨Z,hZ,hNet⟩ := pratt_early_upper_from_reward_net ε he
  let b (z : ℝ) (N : ℕ) := prattEarlyPrimeHeavy z (z+ε/3) N (P N)
  let f (N : ℕ) := ∑ z∈Z,((b z N).card:ℝ)/((P N).card:ℝ)
  have hF : Tendsto f atTop (𝓝 0) := by
    have H (z : ℝ) (hz : z∈Z) :
        Tendsto (fun N : ℕ=>((b z N).card:ℝ)/((P N).card:ℝ)) atTop (𝓝 0) := by
      obtain ⟨hz0,hz1⟩ := hZ z hz
      exact pratt_early_prime_typical_single z (z+ε/12) α (z+ε/3) C c
        hz0.le hz1.le (by linarith) hC hc (by linarith) (by unfold α; linarith)
        P G hP hG hSize hOmit hCnt (hSeries z ⟨hz0,hz1⟩ _ (by linarith))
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
    have hCut : Real.log 2≤T*(ε/3) :=
      (div_le_iff₀ (show 0<ε/3 by linarith)).mp (by linarith)
    have hT0 : 0<T := by
      have H : 0≤Real.log 2/(ε/3) := div_nonneg (Real.log_nonneg (by norm_num)) (by linarith)
      linarith only [H,hBig]
    have hSub : prattEarlyPrimeProfileErrors ε N (P N)⊆Z.biUnion (fun z=>b z N) := by
      intro p hp
      unfold prattEarlyPrimeProfileErrors at hp
      obtain ⟨hIn,k,hk,hBad⟩ := Finset.mem_filter.mp hp
      by_contra h
      have hGood (z : ℝ) (hz : z∈Z) : prattEarlySum z p≤Real.exp (T*(z+ε/3)) := by
        have H : p∉b z N := fun H=>h (Finset.mem_biUnion.mpr ⟨z,hz,H⟩)
        have hMP : prattFullEarlyMass z p≤Real.log (N:ℝ)^(z+ε/3) :=
          le_of_not_gt (fun J=>H (Finset.mem_filter.mpr ⟨hIn,J⟩))
        have hPP := (hP N p hIn).1
        rw [show prattEarlySum z p=prattFullEarlyMass z p by
          simp [prattEarlySum,hPP.primeFactors]]
        exact hMP.trans_eq (by rw [Real.rpow_def_of_pos hL0])
      obtain ⟨hE,hCa⟩ := hNet T p hT0 (hP N p hIn).1.pos hCut hGood k hk
      exact hBad.elim (fun h=>not_lt_of_ge hE h) (fun h=>not_lt_of_ge hCa h)
    have H := (Finset.card_le_card hSub).trans (Finset.card_biUnion_le (s:=Z) (t:=fun z=>b z N))
    unfold f
    rw [← Finset.sum_div,← Nat.cast_sum]
    exact div_le_div_of_nonneg_right (by exact_mod_cast H) (by positivity)

#print axioms pratt_early_prime_profile_conditional
end
end Pratt
