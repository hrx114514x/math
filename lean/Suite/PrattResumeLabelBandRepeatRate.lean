import Suite.PrattResumeLabelActualRepeatBudget
import Suite.PrattResumeLabelDyadicDifferenceBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2400000

private theorem pratt_label_exp_power_dominates (κ s : ℝ) (hκ : 0<κ) (hs : 0<s) :
    ∀ᶠ U : ℝ in atTop,U^s≤Real.exp (U^κ) := by
  let δ := κ/2
  have hδ : 0<δ := by unfold δ; linarith
  have hT : Tendsto (fun U : ℝ=>U^δ) atTop atTop := tendsto_rpow_atTop hδ
  filter_upwards [eventually_ge_atTop (1:ℝ),hT.eventually (eventually_ge_atTop (s/δ))]
    with U hU hL
  change s/δ≤U^δ at hL
  have hUp : 0<U := by linarith
  have hLog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hUp δ)
  rw [Real.log_rpow hUp] at hLog
  have HP : Real.log U≤U^δ/δ := (le_div_iff₀ hδ).mpr (by linarith)
  have HC := mul_le_mul_of_nonneg_left HP hs.le
  have HD := mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hUp.le δ)
  have HE : Real.exp (s*Real.log U)≤Real.exp (U^κ) := by
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ s*(U^δ/δ) := HC
      _ = (s/δ)*U^δ := by ring
      _ ≤ U^δ*U^δ := HD
      _ = _ := by rw [←Real.rpow_add hUp]; congr 1; unfold δ; ring
  rw [mul_comm s,←Real.rpow_def_of_pos hUp] at HE
  exact HE

/-- Actual band repeated-prime contribution has arbitrarily high logarithmic
saving on the true dyad. This arithmetic estimate is unconditional. -/
theorem pratt_label_dyadic_band_repeat_rate (C κ A B : ℝ)
    (hC : 2≤C) (hκ : 0<κ) (hA : 0<A) (hB : 1≤B) :
    ∀ᶠ X : ℕ in atTop, let U := Real.log (X:ℝ)
      ∀ S : Finset ℕ, ∀ W : ℕ→ℝ, (∀ d,|W d|≤U^3) →
      (∑ d∈Finset.Icc 1 (2*X),∑ m∈(Finset.Icc 1 (2*X)).filter (prattLabelHasBandRepeat C κ U S),
        |W d*prattLabelDyadicDifference X (U^B) (d*m+1)|) ≤
      (8*(2+Real.exp 8*(1+B)))*(X:ℝ)*U^(-A) := by
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hExp := Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop hκ)
  filter_upwards [hLog.eventually (eventually_ge_atTop (2:ℝ)),
    hLog.eventually (hExp.eventually (eventually_ge_atTop (2:ℝ))),
    hLog.eventually (pratt_label_exp_power_dominates κ (A+5) hκ (by linarith))] with X hU hExpU hBig
  dsimp only
  intro S W hW
  let U := Real.log (X:ℝ)
  change 2≤U at hU
  change 2≤Real.exp (U^κ) at hExpU
  change U^(A+5)≤Real.exp (U^κ) at hBig
  let Y := ⌈Real.exp (U^κ)⌉₊
  let D := 2+Real.exp 8*(1+B)
  let F (d m : ℕ) := W d*prattLabelDyadicDifference X (U^B) (d*m+1)
  have hU₀ : 0<U := by linarith
  have hD : 0≤D := by unfold D; positivity
  have hY : 2≤Y := by exact_mod_cast hExpU.trans (Nat.le_ceil _)
  have hYb (i : ℕ) (_hi : i∈S) (r : ℕ) (hr : r∈prattLabelBand C κ U i) : Y≤r := by
    apply Nat.ceil_le.mpr
    have H : U^κ≤prattLabelBandStart C κ U i := by
      unfold prattLabelBandStart
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (one_le_pow₀ (by linarith : 1≤8*C) : 1≤(8*C)^i) (Real.rpow_nonneg hU₀.le _)
    exact (Real.exp_le_exp.mpr H).trans
      ((pratt_label_band_mem C κ U i r).mp hr).2.1.le
  have hF (d : ℕ) (_hd : d∈Finset.Icc 1 (2*X)) (m : ℕ) : |F d m|≤D*U^4 := by
    have HH := pratt_label_dyadic_difference_abs X (d*m+1) B hB hU
    unfold F
    rw [abs_mul]
    calc
      _ ≤ U^3*(D*U) := mul_le_mul (hW d) HH (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hF0 (d m : ℕ) (h : 2*X<d*m) : F d m=0 := by
    unfold F prattLabelDyadicDifference
    rw [if_neg (by omega : ¬(X<d*m+1 ∧ d*m+1≤2*X)),mul_zero]
  have hb := pratt_label_actual_repeat_budget C κ U S (2*X) Y hY hYb F (D*U^4) (by positivity) hF hF0
  have hpX : 0<(X:ℝ) := by
    by_contra! H
    have E : X=0 := Nat.eq_zero_of_le_zero (by exact_mod_cast H)
    norm_num [U,E] at hU
  have hL₂ : Real.log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hLog2X : 1+Real.log ((2*X:ℕ):ℝ)≤2*U := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hpX.ne']
    change 1+(Real.log 2+U)≤2*U
    linarith only [hL₂,hU]
  have hDen : Real.exp (U^κ)/2≤(Y:ℝ)-1 := by
    have He : Real.exp (U^κ)≤(Y:ℝ) := Nat.le_ceil _
    linarith
  refine hb.trans ?_
  calc
    _ ≤ ((D*U^4)*((2*X:ℕ):ℝ)*(2*U))/(Real.exp (U^κ)/2) := by
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLog2X (by positivity))
        (by linarith only [hDen,Real.exp_pos (U^κ)])).trans ?_
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hDen
    _ = (8*D)*(X:ℝ)*(U^5/Real.exp (U^κ)) := by push_cast; ring
    _ ≤ (8*D)*(X:ℝ)*(U^5/U^(A+5)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
        (Real.rpow_pos_of_pos hU₀ _) hBig) (by positivity)
    _ = _ := by
      rw [←Real.rpow_natCast U 5,←Real.rpow_sub hU₀]
      norm_num only [Nat.cast_ofNat]
      rw [show (5:ℝ) - (A+5) = -A by ring]

#print axioms pratt_label_dyadic_band_repeat_rate
end
end Pratt
