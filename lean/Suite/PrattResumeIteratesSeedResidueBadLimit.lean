import Suite.PrattResumeIteratesDyadicBV
import Suite.PrattResumeIteratesSeedResidueBadCount
import Suite.PrattResumePrimeDyadElementaryLower

namespace Pratt
open Filter Classical
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

def prattEarlyPrimeMultiplierCut (α : ℝ) (M : ℕ) : ℕ :=
  ⌊Real.exp ((Real.log (M:ℝ))^α)⌋₊

/-- Explicit source small-multiplier exceptional density tends
to zero. An extra +1 absorbs the odd integer endpoint. -/
theorem pratt_early_bad_multiplier_ratio (α : ℝ) (hα : α<1) :
    Tendsto (fun M : ℕ=>((prattEarlyPrimeBadMultipliers M (prattEarlyPrimeMultiplierCut α M)).card+1:ℕ) /
      ((prattSeedPrimeDyad M).card:ℝ)) atTop (𝓝 0) := by
  obtain ⟨K,hK,hRows⟩ := pratt_early_small_multiplier_exception_count
  let c := Real.log 4/6
  have hc : 0<c := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  let V (M : ℕ) := Real.log (M:ℝ)
  have hNat : Tendsto (fun M : ℕ=>(M:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog : Tendsto V atTop atTop := Real.tendsto_log_atTop.comp hNat
  have hExp : Tendsto (fun M : ℕ=>V M^(α-1)) atTop (𝓝 0) := by
    rw [show α-1= -(1-α) by ring]
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr hα)).comp hLog
  have hInv : Tendsto (fun M : ℕ=>1/V M) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hLog
  have hR : Tendsto (fun M : ℕ=>V M/(M:ℝ)^(3/4:ℝ)) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop (r:=(3/4:ℝ)) (by norm_num)).comp_tendsto hNat).tendsto_div_nhds_zero
  let Z (M : ℕ) := (2*K/c)*(1/V M+V M^(α-1))+(6/c)*(V M/(M:ℝ)^(3/4:ℝ))
  have hZ : Tendsto Z atTop (𝓝 0) := by
    simpa only [Z,mul_zero,add_zero] using ((hInv.add hExp).const_mul (2*K/c)).add (hR.const_mul (6/c))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hZ
  · exact Filter.Eventually.of_forall (fun M=>by positivity)
  filter_upwards [hExp.eventually_lt_const (by norm_num : (0:ℝ)<1/4),
    hLog.eventually_ge_atTop (256:ℝ),pratt_prime_dyad_count_elementary,
    eventually_ge_atTop (2:ℕ)] with M hS hV hPi hM
  let U := V M
  let L := prattEarlyPrimeMultiplierCut α M
  have hM1 : (1:ℝ)<M := by exact_mod_cast (show 1<M by omega)
  have hM0 := zero_lt_one.trans hM1
  have hU : 0<U := Real.log_pos hM1
  have hαU := Real.rpow_nonneg hU.le α
  have hL1 : 1≤L := (Nat.le_floor_iff (Real.exp_nonneg _)).mpr
    (by push_cast; exact Real.one_le_exp hαU)
  have hL0 : 0<L := by omega
  have hLexp : (L:ℝ)≤Real.exp (U^α) := Nat.floor_le (Real.exp_nonneg _)
  have hLOG : Real.log (L:ℝ)≤U^α := by
    have H := Real.log_le_log (by exact_mod_cast hL0 : (0:ℝ)<L) hLexp
    rwa [Real.log_exp] at H
  have hSV : U^α≤U/4 := by
    change U^(α-1)<1/4 at hS
    rw [Real.rpow_sub hU,Real.rpow_one] at hS
    have H := (div_lt_iff₀ hU).mp hS
    linarith
  have hLpoly : (L:ℝ)≤(M:ℝ)^(1/4:ℝ) := hLexp.trans (by
    rw [Real.rpow_def_of_pos hM0]
    exact Real.exp_le_exp.mpr (by change U^α≤U*(1/4:ℝ); linarith))
  have hRows' := hRows M L hV hL0 hLpoly
  have hQ1 : (1:ℝ)≤(M:ℝ)^(1/4:ℝ) := Real.one_le_rpow hM1.le (by norm_num)
  have hB : (((prattEarlyPrimeBadMultipliers M L).card+1:ℕ):ℝ)≤
      K*(M:ℝ)/U^2*(1+U^α)+3*(M:ℝ)^(1/4:ℝ) := by
    push_cast
    have H := hRows'.trans (add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add_left hLOG 1) (by positivity))
      (mul_le_mul_of_nonneg_left hLpoly (by norm_num : (0:ℝ)≤2)))
    linarith only [H,hQ1]
  have hL2 : Real.log (2*(M:ℝ))≤2*U := by
    rw [Real.log_mul (by norm_num) hM0.ne']
    have H := Real.log_le_log (by norm_num : (0:ℝ)<2)
      (by exact_mod_cast hM : (2:ℝ)≤M)
    change Real.log 2≤U at H
    change Real.log 2+U≤2*U
    linarith only [H]
  have hPL : (c/2)*(M:ℝ)/U≤((prattSeedPrimeDyad M).card:ℝ) := by
    have H : 0<Real.log (2*(M:ℝ)) := Real.log_pos (by linarith)
    refine (le_of_eq (by ring : (c/2)*(M:ℝ)/U=c*(M:ℝ)/(2*U))).trans ?_
    exact (div_le_div_of_nonneg_left (by positivity) H hL2).trans (by simpa only [←pratt_seed_prime_dyad_eq_sparse] using hPi)
  change _≤Z M
  apply (div_le_div_of_nonneg_right hB (by positivity)).trans
  apply (div_le_div_of_nonneg_left (by positivity) (by positivity : 0<(c/2)*(M:ℝ)/U) hPL).trans_eq
  change (K*(M:ℝ)/U^2*(1+U^α)+3*(M:ℝ)^(1/4:ℝ))/((c/2)*(M:ℝ)/U)=Z M
  have hRpow : (M:ℝ)^(1/4:ℝ)*(M:ℝ)^(3/4:ℝ)=(M:ℝ) := by
    rw [←Real.rpow_add hM0,show (1/4:ℝ)+3/4=1 by norm_num,Real.rpow_one]
  dsimp only [Z]
  change _=(2*K/c)*(1/U+U^(α-1))+(6/c)*(U/(M:ℝ)^(3/4:ℝ))
  rw [Real.rpow_sub hU,Real.rpow_one]
  have hD : (M:ℝ)^(1/4:ℝ)/(M:ℝ)=1/(M:ℝ)^(3/4:ℝ) :=
    (div_eq_div_iff hM0.ne' (Real.rpow_pos_of_pos hM0 _).ne').mpr (by simpa only [one_mul] using hRpow)
  calc
    _ = (2*K/c)*(1/U+U^α/U)+(6/c)*(U*((M:ℝ)^(1/4:ℝ)/(M:ℝ))) := by
      field_simp [hc.ne',hU.ne',hM0.ne']; ring
    _ = _ := by rw [hD]; ring

#print axioms pratt_early_bad_multiplier_ratio
end
end Pratt
