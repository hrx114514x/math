import Suite.PrattResumeLabelAllBands
import Suite.PrattResumeLabelUnmarkedAllowed
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2350000

theorem pratt_label_affine_log_pow_subpower (L C ε : ℝ) (k : ℕ)
    (hL : 0≤L) (hC : 0≤C) (hε : 0<ε) :
    ∀ᶠ U : ℝ in atTop,(L*Real.log U+C)^k≤U^ε := by
  let δ := ε/(2*((k+1:ℕ):ℝ))
  have hδ : 0<δ := div_pos hε (by positivity)
  let A := L/δ+C
  have hlim : Tendsto (fun U : ℝ=>U^δ) atTop atTop := tendsto_rpow_atTop hδ
  filter_upwards [hlim.eventually (eventually_ge_atTop A),eventually_ge_atTop (1:ℝ)]
    with U hA hU
  change A≤U^δ at hA
  have hUb : 0<U := by linarith
  have hUδ : 1≤U^δ := Real.one_le_rpow hU hδ.le
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hUb δ)
  rw [Real.log_rpow hUb] at hlog
  have hlog' : Real.log U≤U^δ/δ := (le_div_iff₀ hδ).mpr (by linarith)
  have H : L*Real.log U+C≤U^(2*δ) := by
    rw [two_mul,Real.rpow_add hUb]
    calc
      _ ≤ L*(U^δ/δ)+C*U^δ := add_le_add (mul_le_mul_of_nonneg_left hlog' hL)
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hUδ hC)
      _ = A*U^δ := by unfold A; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hUb.le _)
  have hpow : 2*δ*(k:ℝ)≤ε := by
    unfold δ
    have heq : ε/(2*((k+1:ℕ):ℝ))*(2*((k+1:ℕ):ℝ))=ε :=
      div_mul_cancel₀ _ (by positivity)
    have HH : (k:ℝ)≤((k+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ k
    have hD := mul_le_mul_of_nonneg_left HH (show 0≤2*(ε/(2*((k+1:ℕ):ℝ))) by positivity)
    nlinarith only [hD,heq]
  calc
    _ ≤ (U^(2*δ))^k := pow_le_pow_left₀ (add_nonneg (mul_nonneg hL (Real.log_nonneg hU)) hC) H _
    _ = U^((2*δ)*(k:ℝ)) := by rw [←Real.rpow_natCast,←Real.rpow_mul hUb.le]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hU hpow

theorem pratt_label_unmarked_allowed_subpower (C θ κ ε : ℝ) (k : ℕ)
    (hC : 2≤C) (hθκ : κ<θ) (hε : 0<ε) :
    ∀ᶠ U : ℝ in atTop,
      ((prattLabelSmallAllowedSets (prattLabelAllBands C θ κ U) k).card:ℝ)≤U^ε := by
  let L := (θ-κ)/Real.log (8*C)
  have hp : 0<Real.log (8*C) := Real.log_pos (by linarith)
  have hL : 0≤L := div_nonneg (sub_nonneg.mpr hθκ.le) hp.le
  have hlim : Tendsto (fun U : ℝ=>U^(ε/2)) atTop atTop := tendsto_rpow_atTop (by linarith)
  filter_upwards [pratt_label_legal_eventual C θ κ hC hθκ,
    pratt_label_affine_log_pow_subpower L 2 (ε/2) k hL (by norm_num) (by linarith),
    hlim.eventually (eventually_ge_atTop (k:ℝ)),eventually_ge_atTop (1:ℝ)]
    with U hL0 hPow hK hU
  let S := prattLabelAllBands C θ κ U
  have hA : prattLabelLegalLimit C θ κ U≤L*Real.log U := by
    unfold prattLabelLegalLimit L
    have H := Real.log_nonneg (show 1≤C by linarith)
    calc
      _ ≤ ((θ-κ)*Real.log U)/Real.log (8*C) := div_le_div_of_nonneg_right (by linarith) hp.le
      _ = _ := by ring
  have hS : (S.card:ℝ)+1≤L*Real.log U+2 := by
    unfold S prattLabelAllBands
    rw [Finset.card_range,Nat.cast_add,Nat.cast_one]
    have H := Nat.floor_le hL0
    linarith
  calc
    _ ≤ (k:ℝ)*((S.card:ℝ)+1)^k := by
      exact_mod_cast pratt_label_small_allowed_count S k
    _ ≤ (k:ℝ)*(L*Real.log U+2)^k := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hS _) (by positivity)
    _ ≤ U^(ε/2)*U^(ε/2) :=
      mul_le_mul hK hPow (pow_nonneg (add_nonneg (mul_nonneg hL (Real.log_nonneg hU)) (by norm_num : 0≤(2:ℝ))) _) (by positivity)
    _ = _ := by rw [←Real.rpow_add (by linarith : 0<U)]; congr 1; ring

#print axioms pratt_label_unmarked_allowed_subpower
end
end Pratt
