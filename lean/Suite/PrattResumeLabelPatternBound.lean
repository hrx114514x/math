import Suite.PrattResumeLabelHughesInterface
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Pratt
open Filter
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2000000

/-- Every legal index sits in the exact finite logarithmic cutoff. -/
theorem pratt_label_band_index_bound (C θ κ U : ℝ) (i : ℕ)
    (hC : 2≤C) (hU : 1≤U)
    (hi : C*prattLabelBandStart C κ U i≤U^θ) :
    (i:ℝ)≤((θ-κ)/Real.log (8*C))*Real.log U := by
  have hU₀ : 0<U := by linarith
  have hC₀ : 0<C := by linarith
  have h8 : 0<8*C := by positivity
  have hL : 0<Real.log (8*C) := Real.log_pos (by linarith)
  have H := Real.log_le_log (by unfold prattLabelBandStart; positivity) hi
  rw [prattLabelBandStart,Real.log_mul hC₀.ne' (by positivity),
    Real.log_mul (by positivity : ((8*C)^i:ℝ)≠0)
      (Real.rpow_pos_of_pos hU₀ κ).ne',
    Real.log_pow,Real.log_rpow hU₀,Real.log_rpow hU₀] at H
  have H₀ : 0≤Real.log C := Real.log_nonneg (by linarith)
  calc
    _ ≤ ((θ-κ)*Real.log U)/Real.log (8*C) :=
      (le_div_iff₀ hL).mpr (by nlinarith only [H,H₀])
    _ = _ := by ring

theorem pratt_label_band_patterns_count (C θ κ U : ℝ) (k : ℕ) (S : Finset ℕ)
    (hC : 2≤C) (hU : 1≤U) (hθκ : κ≤θ)
    (hS : ∀ i∈S,C*prattLabelBandStart C κ U i≤U^θ) :
    (((S.powersetCard k).card):ℝ)≤
      ((((θ-κ)/Real.log (8*C))*Real.log U)+1)^k := by
  let L := ((θ-κ)/Real.log (8*C))*Real.log U
  have hL : 0≤L := mul_nonneg (div_nonneg (sub_nonneg.mpr hθκ)
    (Real.log_nonneg (by linarith))) (Real.log_nonneg hU)
  have HS : S⊆Finset.range (⌊L⌋₊+1) := by
    intro i hi
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_iff.mpr
    exact (Nat.le_floor_iff hL).mpr (pratt_label_band_index_bound C θ κ U i hC hU (hS i hi))
  have H : (S.card:ℝ)≤L+1 := by
    have HA := Finset.card_le_card HS
    rw [Finset.card_range] at HA
    exact (show (S.card:ℝ)≤(⌊L⌋₊:ℝ)+1 by exact_mod_cast HA).trans
      (add_le_add_right (Nat.floor_le hL) 1)
  rw [Finset.card_powersetCard]
  exact (show ((S.card.choose k):ℝ)≤(S.card:ℝ)^k by exact_mod_cast Nat.choose_le_pow S.card k).trans
    (pow_le_pow_left₀ (by positivity) H _)

#print axioms pratt_label_band_patterns_count
end
end Pratt
