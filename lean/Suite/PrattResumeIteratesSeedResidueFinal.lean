import Suite.PrattResumeIteratesSeedResidueLarge
import Suite.PrattResumeIteratesSeedResidueBadLimit
import Suite.PrattResumeIteratesEarlyPrimeUpperExact

namespace Pratt
open Filter Set Classical
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

/-- The actual early prime-residue dyad input follows from the
proved one- and two-class Selberg sieve, with no added hypothesis. -/
theorem pratt_early_residue_dyad_input_proved : PrattEarlyResidueDyadInput := by
  intro α hα
  obtain ⟨K,Y₀,hK,hY₀,hRow⟩ := pratt_early_prime_residue_large_multiplier_row
  let G (N : ℕ) := prattEarlyPrimeGoodMultipliers (N/2) (prattEarlyPrimeMultiplierCut α (N/2))
  have hSample (N : ℕ) : prattSeedPrimeDyad (N/2)⊆prattEarlyDyadPrimeSample N := by
    intro p hp
    obtain ⟨hp,hP⟩ := Finset.mem_filter.mp hp
    obtain ⟨hLo,hHi⟩ := Finset.mem_Ioc.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hLo,by omega⟩,hP⟩
  have hSubset (N : ℕ) : G N⊆prattEarlyDyadPrimeSample N :=
    fun p hp=>hSample N (Finset.mem_sdiff.mp hp).1
  refine ⟨2*K,G,by positivity,hSubset,?_,?_⟩
  · have hHalf : Tendsto (fun N : ℕ=>N/2) atTop atTop := by
      apply tendsto_atTop_atTop.mpr
      intro c
      exact ⟨2*c,fun N hN=>by omega⟩
    have hDom := (pratt_early_bad_multiplier_ratio α hα.2).comp hHalf
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hDom
    · exact Filter.Eventually.of_forall (fun N=>by positivity)
    · filter_upwards [hHalf.eventually pratt_prime_dyad_count_elementary,eventually_ge_atTop (4:ℕ)] with N hPi hN
      let M := N/2
      let L := prattEarlyPrimeMultiplierCut α M
      let B := prattEarlyPrimeBadMultipliers M L
      let P := prattEarlyDyadPrimeSample N
      let S := prattSeedPrimeDyad M
      have hCard : (P\G N).card≤B.card+1 := by
        have hS : P\G N⊆B∪{N} := by
          intro p hp
          obtain ⟨hpP,hpG⟩ := Finset.mem_sdiff.mp hp
          obtain ⟨hpI,hpP⟩ := Finset.mem_filter.mp hpP
          obtain ⟨hLo,hHi⟩ := Finset.mem_Ioc.mp hpI
          by_cases h : p≤2*M
          · have hpS : p∈S := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hLo,h⟩,hpP⟩
            exact Finset.mem_union.mpr (Or.inl (by
              by_contra hnot
              exact hpG (Finset.mem_sdiff.mpr ⟨hpS,hnot⟩)))
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr (by omega)))
        exact (Finset.card_le_card hS).trans (by
          simpa only [Finset.card_singleton] using Finset.card_union_le B ({N}:Finset ℕ))
      have hDen : ((S.card:ℕ):ℝ)≤(P.card:ℝ) := Nat.cast_le.mpr (Finset.card_le_card (hSample N))
      change (Real.log 4/6)*(M:ℝ)/Real.log (2*(M:ℝ))≤
        (prattSparsePrimeDyad M).card at hPi
      have hM0 : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
      have hM2 : (2:ℝ)≤M := by exact_mod_cast (show 2≤M by omega)
      have hLog0 : 0<Real.log (2*(M:ℝ)) := Real.log_pos (by linarith only [hM2])
      rw [←pratt_seed_prime_dyad_eq_sparse] at hPi
      have hSpos : (0:ℝ)<S.card :=
        (div_pos (mul_pos (div_pos (Real.log_pos (by norm_num)) (by norm_num)) hM0) hLog0).trans_le hPi
      change ((P\G N).card:ℝ)/(P.card:ℝ)≤((B.card+1:ℕ):ℝ)/(S.card:ℝ)
      exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hCard) (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) hSpos hDen)
  · have hHalf : Tendsto (fun N : ℕ=>N/2) atTop atTop := by
      apply tendsto_atTop_atTop.mpr
      intro c
      exact ⟨2*c,fun N hN=>by omega⟩
    have hLog := Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    have hExp := Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop hα.1).comp hLog)
    filter_upwards [hHalf.eventually (hExp.eventually_ge_atTop Y₀),eventually_ge_atTop (6:ℕ)] with N hNY hN
    intro q hq
    let M := N/2
    let U := Real.log (M:ℝ)
    let Y := Real.exp (U^α)
    let L := prattEarlyPrimeMultiplierCut α M
    let A := (G N).filter (fun p=>q∈(p-1).primeFactors)
    have hqP := (Finset.mem_filter.mp hq).2
    have hq0 : (0:ℝ)<q := by exact_mod_cast hqP.pos
    change Y₀≤Y at hNY
    have hRow' := hRow M q Y hNY hqP A (fun p hp=>(Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1)
      (by
        intro p hp
        obtain ⟨hpG,hpQ⟩ := Finset.mem_filter.mp hp
        have hpNot := (Finset.mem_sdiff.mp hpG).2
        have hpS := (Finset.mem_sdiff.mp hpG).1
        have hL : ¬(p-1)/q≤L := by
          intro h
          apply hpNot
          simp only [prattEarlyPrimeBadMultipliers,Finset.mem_filter]
          exact ⟨hpS,q,hpQ,h⟩
        refine ⟨hpQ,?_⟩
        have H : L+1≤(p-1)/q := by omega
        exact (Nat.lt_floor_add_one Y).trans_le (by exact_mod_cast H))
    rw [show Real.log Y=U^α by dsimp only [Y]; rw [Real.log_exp]] at hRow'
    have hM3 : 3≤M := by dsimp [M]; omega
    have hMN : M≤N := by dsimp [M]; omega
    have hNM : N≤3*M := by dsimp [M]; omega
    have hMPos : (1:ℝ)<M := by exact_mod_cast (show 1<M by omega)
    have hM0 := zero_lt_one.trans hMPos
    have hU := Real.log_pos hMPos
    have hLpos : 0<Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1<N by omega))
    have hLog : Real.log (N:ℝ)≤2*U := by
      have hCmp := Real.log_le_log (show (0:ℝ)<N by positivity) (show (N:ℝ)≤3*(M:ℝ) by exact_mod_cast hNM)
      rw [Real.log_mul (by norm_num) hM0.ne'] at hCmp
      have H := Real.log_le_log (by norm_num : (0:ℝ)<3) (by exact_mod_cast hM3 : (3:ℝ)≤M)
      change Real.log 3≤U at H
      change Real.log (N:ℝ)≤Real.log 3+U at hCmp
      linarith only [H,hCmp]
    have hPwr : (Real.log (N:ℝ))^α≤2*(U^α) := by
      calc
        _ ≤ (2*U)^α := Real.rpow_le_rpow hLpos.le hLog hα.1.le
        _ = (2:ℝ)^α*U^α := Real.mul_rpow (by norm_num) hU.le
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hα.2.le)
          (Real.rpow_nonneg hU.le _)
    refine hRow'.trans ?_
    calc
      _ = (2*K)*(M:ℝ)/((q:ℝ)*(2*U^α)) := by ring
      _ ≤ (2*K)*(M:ℝ)/((q:ℝ)*(Real.log (N:ℝ))^α) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hPwr hq0.le)
      _ ≤ (2*K)*(N:ℝ)/((q:ℝ)*(Real.log (N:ℝ))^α) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hMN) (by positivity)) (by positivity)
      _ = _ := by ring

#print axioms pratt_early_residue_dyad_input_proved
end
end Pratt
