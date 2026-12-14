import Suite.PrattResumeLabelCramerBound
import Suite.PrattResumeLabelMarkedActualReindex

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1900000

/-- Uniform bound for the actual dyadic discrepancy kernel, including zero
outside the dyad. -/
theorem pratt_label_dyadic_difference_abs (X n : ℕ) (B : ℝ) (hB : 1≤B)
    (hU : 2≤Real.log (X:ℝ)) :
    |prattLabelDyadicDifference X ((Real.log (X:ℝ))^B) n|≤
      (2+Real.exp 8*(1+B))*Real.log (X:ℝ) := by
  let U := Real.log (X:ℝ)
  have hUp : 0<U := by dsimp [U]; linarith
  have hB₀ : 0≤B := zero_le_one.trans hB
  have hL₂ : Real.log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hXp : 0<(X:ℝ) := by
    by_contra! H
    have E : X=0 := Nat.eq_zero_of_le_zero (by exact_mod_cast H)
    norm_num [E] at hU
  have hLog2X : Real.log ((2*X:ℕ):ℝ)≤U+1 := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hXp.ne']
    change Real.log 2+U≤U+1
    linarith only [hL₂]
  have hW₂ : 2≤U^B := hU.trans (by
    rw [←Real.rpow_one U] at *
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith only [hU] : 1≤U) hB)
  unfold prattLabelDyadicDifference
  split
  · rename_i hN
    have hN' : 1<n := by
      have hXX : 1<X := by
        by_contra! h
        have hh : X=1 := by
          have : 0<X := by exact_mod_cast hXp
          omega
        norm_num [hh] at hU
      omega
    have HL := pratt_label_von_mangoldt_bound n hN'
    have HC := pratt_label_cramer_bound (U^B) hW₂ n
    rw [Real.log_rpow hUp] at HC
    have hlogN : Real.log (n:ℝ)≤U+1 :=
      (Real.log_le_log (by exact_mod_cast (show 0<n by omega))
        (show (n:ℝ)≤((2*X:ℕ):ℝ) by exact_mod_cast hN.2)).trans hLog2X
    have HlogU := Real.log_le_sub_one_of_pos hUp
    have hCoef : 1+B*Real.log U≤(1+B)*U := by
      have EE := mul_le_mul_of_nonneg_left HlogU hB₀
      nlinarith only [EE,hU,hB₀]
    change |prattLabelVonMangoldt n-prattLabelCramer (U^B) n|≤(2+Real.exp 8*(1+B))*U
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg HL.1,abs_of_nonneg HC.1]
    have HCR := HC.2.trans (mul_le_mul_of_nonneg_left hCoef (Real.exp_pos _).le)
    nlinarith only [HCR,HL.2,hlogN,hU]
  · rw [abs_zero]
    positivity

#print axioms pratt_label_dyadic_difference_abs
end
end Pratt
