import Suite.PrattV40QuantitativeSourceLiteralLowerMarginal

namespace QuantitativePratt
open Classical Filter
open scoped BigOperators ENNReal
noncomputable section

theorem source_literal_small_powers : ∀ᶠ k : ℕ in atTop,
    sourceLiteralShortLogRate^k ≤ ENNReal.ofReal (1/268435456) := by
  let a := sourceLiteralShortLogRate
  have ht : a<1 := source_literal_short_log_rate_lt_one
  have ha : a≠⊤ := (ht.trans ENNReal.one_lt_top).ne
  have hR : a.toReal<1 := by
    exact (ENNReal.toReal_lt_toReal ha ENNReal.one_ne_top).2 ht
  have H := (tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.toReal_nonneg hR).eventually
    (gt_mem_nhds (show (0:ℝ)<1/268435456 by norm_num))
  filter_upwards [H] with k hk
  have hk' : a.toReal^k ≤ (1/268435456:ℝ) := hk.le
  change a^k≤_
  rw [← ENNReal.ofReal_toReal ha,← ENNReal.ofReal_pow (by positivity)]
  exact ENNReal.ofReal_le_ofReal hk'

theorem source_literal_cutoff_light_block :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℝ, ∀ P : Finset ℕ, ∀ hP : ∀ p ∈ P,p.Prime,
      2*(n:ℝ)≤y → sourceAllPrimesThrough P y → ∀ b : Pratt.PrattFKLState P,
      (∑' t : SmoothHistory P hP (sourceLiteralLength n) b,
        if sourceLiteralLightWord n (1/10000) (smoothHistoryWord hP (sourceLiteralLength n) b t)
        then smoothHistoryWeight hP (sourceLiteralLength n) b t else 0)
        ≤ ENNReal.ofReal (1-1/134217728) := by
  obtain ⟨M,hMulti⟩ := actual_source_multi_row_gap (1/10000) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨K,hK⟩ := eventually_atTop.1 source_literal_small_powers
  have hR := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hLog := Real.tendsto_log_atTop.comp hR
  filter_upwards [hR.eventually (eventually_ge_atTop M),eventually_ge_atTop (max 2 K),
    hLog.eventually (eventually_ge_atTop (max 1 (K:ℝ)))] with n hM hN hLn
  change max 1 (K:ℝ) ≤ Real.log (n:ℝ) at hLn
  intro y P hP hy hPy b
  let k := sourceLiteralPrefixLength n
  let s := sourceLiteralBurnLength n
  let J := sourceLiteralProbeLength n
  let l := sourceLiteralLength n
  have hn : 1 < n := by omega
  have hnR : (1:ℝ)≤n := by exact_mod_cast hn.le
  have h2 : 2∈P := (hPy 2).2 ⟨Nat.prime_two,by push_cast; linarith⟩
  have hL1 := (le_max_left (1:ℝ) (K:ℝ)).trans hLn
  have hS : 1 ≤ Real.sqrt (Real.log n) := by
    simpa using Real.sqrt_le_sqrt hL1
  have hT : K≤s := by
    have hr : (K:ℝ) ≤ 10*Real.log n := by linarith [(le_max_right (1:ℝ) (K:ℝ)).trans hLn]
    exact_mod_cast hr.trans (Nat.le_ceil (10*Real.log (n:ℝ)))
  have hTk : K≤k := by
    have hh := (le_max_right 2 K).trans hN
    dsimp [k,sourceLiteralPrefixLength]
    omega
  let w (t : SmoothHistory P hP l b) := smoothHistoryWord hP l b t
  let wt (t : SmoothHistory P hP l b) := smoothHistoryWeight hP l b t
  let A (t : SmoothHistory P hP l b) := sourceMultiWordAdmissible n 1 (1/10000) (w t)
  let B (t : SmoothHistory P hP l b) := sourceFullWordLog ((w t).take k)<(4/5:ℝ)*k
  let C (t : SmoothHistory P hP l b) := sourceFullWordLog (((w t).drop k).take s)<8*Real.log n
  have hm : (∑' t,if A t then wt t else 0) ≤ ENNReal.ofReal (1-1/67108864) := by
    have H := hMulti n 1 y P hP hM (by norm_num) hS (by simpa using hy) hPy b
    rw [source_stage_block_length_one n] at H
    exact H
  have hkl : l=(s+J)+k := by dsimp [l,k,s,J,sourceLiteralLength]; omega
  have hkl' : l=J+s+k := by omega
  have hb : (∑' t,if B t then wt t else 0) ≤ ENNReal.ofReal (1/268435456) := by
    change (∑' t : SmoothHistory P hP l b,
      if sourceFullWordLog ((smoothHistoryWord hP l b t).take k)<(4/5:ℝ)*k
      then smoothHistoryWeight hP l b t else 0) ≤ _
    rw [hkl,source_smooth_prefix_predicate_mass hP k (s+J) b
      (fun v=>sourceFullWordLog v<(4/5:ℝ)*k)]
    exact (source_actual_short_log_mass hP h2 k b).trans (hK k hTk)
  have hc : (∑' t,if C t then wt t else 0) ≤ ENNReal.ofReal (1/268435456) := by
    change (∑' t : SmoothHistory P hP l b,
      if sourceFullWordLog (((smoothHistoryWord hP l b t).drop k).take s)<8*Real.log n
      then smoothHistoryWeight hP l b t else 0) ≤ _
    rw [hkl']
    refine (source_smooth_burn_prefix_log_small hP h2 k s J b _ ?_).trans (hK s hT)
    have H : 10*Real.log (n:ℝ) ≤ (s:ℝ) := Nat.le_ceil _
    linarith
  calc
    _ ≤ ∑' t : SmoothHistory P hP l b,
        ((if A t then wt t else 0)+(if B t then wt t else 0)+(if C t then wt t else 0)) := by
      apply ENNReal.tsum_le_tsum
      intro t
      by_cases ht : sourceLiteralLightWord n (1/10000) (w t)
      · rw [if_pos ht]
        by_cases hB : B t
        · rw [if_pos hB]
          exact le_trans (le_add_left (by rfl)) (le_add_right (by rfl))
        by_cases hC : C t
        · rw [if_pos hC]
          exact le_add_left (by rfl)
        have hB' : (4/5:ℝ)*k ≤ sourceFullWordLog ((w t).take k) := le_of_not_gt hB
        have hN' : 0 ≤ (n:ℝ) := by positivity
        have hh : (3:ℝ)*n ≤ (4/5:ℝ)*k := by
          dsimp [k,sourceLiteralPrefixLength]
          push_cast
          linarith
        have hm' : A t := source_literal_light_with_lower_is_multi n _ (w t) hn
          (smoothHistoryWord_length hP l b t) (smoothHistoryWord_all_ge_two hP h2 l b t)
          ht (hh.trans hB') (le_of_not_gt hC)
        rw [if_pos hm']
        exact le_trans (le_add_right (by rfl)) (le_add_right (by rfl))
      · rw [if_neg ht]
        exact zero_le _
    _ ≤ ENNReal.ofReal (1-1/67108864)+ENNReal.ofReal (1/268435456)+ENNReal.ofReal (1/268435456) := by
      rw [ENNReal.tsum_add,ENNReal.tsum_add]
      exact add_le_add (add_le_add hm hb) hc
    _ = _ := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num

#print axioms source_literal_cutoff_light_block

end
end QuantitativePratt
