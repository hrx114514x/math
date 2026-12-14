import Suite.PrattV40QuantitativeMiddleSavingDominates
import Suite.PrattV40QuantitativeSourcePowerThresholdRounding
import Suite.PrattV40QuantitativeSourceCarmichaelPowerMass
import Suite.PrattV40QuantitativeSourceMiddleExceptionAsymptotic

namespace QuantitativePratt
open Classical Filter
open scoped BigOperators
noncomputable section

theorem source_power_parent_gt_threshold (W X q : ℕ) (hq : q∈sourcePowerBadParent W X) : W<q := by
  have hI := Finset.mem_filter.mp hq
  have h2 := (Finset.mem_Icc.mp hI.1).1
  have hpos : 0<q-1 := by omega
  have hB := hI.2.2
  unfold sourceNoLargeProperPower at hB
  push_neg at hB
  obtain ⟨p,hp,hE,hPow⟩:=hB
  have hPrime := Nat.prime_of_mem_primeFactors hp
  have hd := (hPrime.pow_dvd_iff_le_factorization hpos.ne').mpr
    (le_refl ((q-1).factorization p))
  have hD := Nat.le_of_dvd hpos hd
  omega

theorem source_typical_power_cutoff_sizes (γ : ℝ) (hγ : 0<γ) :
    ∀ᶠ T : ℝ in atTop,
      let R := Real.log T
      let G := Real.exp (γ*(sourceLogStar T:ℝ))
      let S := T*R/G
      let A := Nat.floor (Real.exp (S/4))
      2≤A ∧ ⌊T⌋₊≤A^2 ∧ (Nat.log 2 (A^2):ℝ)≤S ∧
      1/((A:ℝ)-1)+1/(A:ℝ)≤6*Real.exp (-S/4) := by
  have H := source_logstar_gain_subpower γ 2 hγ (by norm_num)
  filter_upwards [H,eventually_ge_atTop (64:ℝ)] with T hG hT
  intro R G S A
  have hR0 : 0<R := Real.log_pos (by linarith)
  have hG0 : 0<G := Real.exp_pos _
  have hGR : G≤R := by simpa [G,R] using hG
  have hST : T≤S := (le_div_iff₀ hG0).mpr (mul_le_mul_of_nonneg_left hGR (by linarith))
  have hS0 : 0<S := by linarith
  have hE : 4≤Real.exp (S/4) := by linarith [Real.add_one_le_exp (S/4)]
  have hA2 : 2≤A := Nat.le_floor (by exact_mod_cast (show (2:ℝ)≤Real.exp (S/4) by linarith))
  have hAhalf : Real.exp (S/4)/2≤(A:ℝ) := by
    dsimp [A]
    linarith [Nat.lt_floor_add_one (Real.exp (S/4))]
  have hAlog : Real.log (A:ℝ)≤S/4 := by
    have H := Real.log_le_log (show (0:ℝ)<A by exact_mod_cast (show 0<A by omega))
      (Nat.floor_le (Real.exp_nonneg (S/4)))
    simpa [A,Real.log_exp] using H
  have hAheight : (Nat.log 2 (A^2):ℝ)≤S := by
    have H := source_natLog_le_real_log_div (A^2) (by positivity)
    have hL : (1/2:ℝ)≤Real.log 2 := by linarith [Real.log_two_gt_d9]
    have H' := (le_div_iff₀ (Real.log_pos (by norm_num))).mp H
    rw [Nat.cast_pow,Real.log_pow] at H'
    norm_num at H'
    have H₀ : 0≤(Nat.log 2 (A^2):ℝ) := by positivity
    have HC := mul_le_mul_of_nonneg_left hL H₀
    nlinarith
  have hA2big : (T:ℝ)≤(A:ℝ)^2 := by
    have hA8 : S/8≤(A:ℝ) := by linarith [Real.add_one_le_exp (S/4)]
    have H := pow_le_pow_left₀ (by positivity : 0≤S/8) hA8 2
    nlinarith [mul_nonneg (show 0≤S-64 by linarith) hS0.le]
  have hFloor : ⌊T⌋₊≤A^2 := by
    exact_mod_cast (Nat.floor_le (show 0≤T by linarith)).trans (show T≤((A^2:ℕ):ℝ) by push_cast; exact hA2big)
  refine ⟨hA2,hFloor,hAheight,(source_near_square_reciprocal A hA2).trans ?_⟩
  have H := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤3) (by positivity : 0<Real.exp (S/4)/2) hAhalf
  refine H.trans_eq ?_
  rw [show -S/4=-(S/4) by ring,Real.exp_neg]
  ring

#print axioms source_power_parent_gt_threshold
#print axioms source_typical_power_cutoff_sizes
end
end QuantitativePratt
