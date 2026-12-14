import Suite.PrattResumeLabelPatternBound

namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1600000

/-- For every fixed number k of occupied bands the number of patterns is
eventually smaller than any positive logarithmic power in the source X. -/
theorem pratt_label_band_patterns_subpower (C θ κ ε : ℝ) (k : ℕ)
    (hC : 2≤C) (hθκ : κ≤θ) (hε : 0<ε) :
    ∀ᶠ U : ℝ in atTop, ∀ S : Finset ℕ,
      (∀ i∈S,C*prattLabelBandStart C κ U i≤U^θ) →
      (((S.powersetCard k).card):ℝ)≤U^ε := by
  let L := (θ-κ)/Real.log (8*C)
  have hL : 0≤L := div_nonneg (sub_nonneg.mpr hθκ) (Real.log_nonneg (by linarith))
  let δ := ε/(2*((k+1:ℕ):ℝ))
  have hk₁ : (0:ℝ)<(k+1:ℕ) := by positivity
  have hδ : 0<δ := div_pos hε (by positivity)
  let A := L/δ+1
  have hlim : Tendsto (fun U : ℝ=>U^δ) atTop atTop := tendsto_rpow_atTop hδ
  filter_upwards [hlim.eventually (eventually_ge_atTop A),eventually_ge_atTop (1:ℝ)]
    with U hA hU S hS
  change A≤U^δ at hA
  have hUb : 0<U := by linarith
  have hUδ : 1≤U^δ := Real.one_le_rpow hU hδ.le
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hUb δ)
  rw [Real.log_rpow hUb] at hlog
  have hlog' : Real.log U≤U^δ/δ := (le_div_iff₀ hδ).mpr (by linarith)
  have H : L*Real.log U+1≤U^(2*δ) := by
    rw [two_mul,Real.rpow_add hUb]
    calc
      _ ≤ L*(U^δ/δ)+U^δ := add_le_add (mul_le_mul_of_nonneg_left hlog' hL) hUδ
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
    _ ≤ (L*Real.log U+1)^k := pratt_label_band_patterns_count C θ κ U k S hC hU hθκ hS
    _ ≤ (U^(2*δ))^k := pow_le_pow_left₀ (add_nonneg (mul_nonneg hL (Real.log_nonneg hU)) zero_le_one) H _
    _ = U^((2*δ)*(k:ℝ)) := by rw [←Real.rpow_natCast,←Real.rpow_mul hUb.le]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hU hpow

#print axioms pratt_label_band_patterns_subpower
end
end Pratt
