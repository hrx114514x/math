import Suite.PrattV40QuantitativeLogStarTower
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace QuantitativePratt
open Filter
noncomputable section

theorem source_logstar_doublelog_separation (C : ℝ) (hC : 0 < C) :
    ∀ᶠ T : ℝ in atTop, C*(sourceLogStar T:ℝ) ≤ Real.log (Real.log T) := by
  let N := Nat.ceil (64*C+64)
  filter_upwards [sourceLogStar_eventually_large (N+8),eventually_ge_atTop (2:ℝ)] with T hF hT
  let F := sourceLogStar T
  let j := F-3
  have hF8 : 8 ≤ F := by omega
  have hj : j+3=F := by omega
  have hF' : j+2 < F := by omega
  have H : sourceLogStarTower (j+2) < T := by
    exact lt_of_not_ge (fun h => (not_le_of_gt hF') (sourceLogStar_le_iff.mpr h))
  have H1 : sourceLogStarTower (j+1) < Real.log T :=
    (Real.lt_log_iff_exp_lt (by linarith : 0 < T)).mpr H
  have hL0 : 0 < Real.log T := Real.log_pos (by linarith)
  have H2 : sourceLogStarTower j < Real.log (Real.log T) := (Real.lt_log_iff_exp_lt hL0).mpr H1
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg _
  have hFj : (F:ℝ) = (j:ℝ)+3 := by exact_mod_cast hj.symm
  have hN : 64*C+64 ≤ (j:ℝ) := by
    have hN' : 64*C+64 ≤ (N:ℝ) := Nat.le_ceil _
    exact hN'.trans (by exact_mod_cast (show N ≤ j by omega))
  have hE := Real.pow_div_factorial_le_exp (sourceLogStarTower (j-1))
    (by linarith [sourceLogStarTower_linear (j-1)] : 0 ≤ sourceLogStarTower (j-1)) 2
  norm_num at hE
  have hJ : (j:ℝ) ≤ sourceLogStarTower (j-1) := by
    have H := sourceLogStarTower_linear (j-1)
    rw [Nat.cast_sub (show 1≤j by omega),Nat.cast_one] at H
    linarith
  have hh := pow_le_pow_left₀ hj0 hJ 2
  have h2 : (j:ℝ)^2/2 ≤ sourceLogStarTower j := by
    have HG := (div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ)≤2)).trans hE
    have he : sourceLogStarTower ((j-1)+1) = sourceLogStarTower j :=
      congrArg sourceLogStarTower (by omega)
    exact HG.trans_eq he
  have hJ2 : C*(F:ℝ) ≤ (j:ℝ)^2/2 := by
    rw [hFj]
    have h1 := mul_nonneg (show 0 ≤ (j:ℝ)-4*C by linarith) hj0
    have h2 := mul_nonneg (show 0 ≤ (j:ℝ)-6 by linarith) hC.le
    nlinarith
  exact hJ2.trans (h2.trans H2.le)

theorem source_logstar_gain_subpower (gamma a : ℝ) (hγ : 0 < gamma) (ha : 0 < a) :
    ∀ᶠ T : ℝ in atTop, Real.exp (gamma*(sourceLogStar T:ℝ)) ≤
      (Real.log T)^(a/2) := by
  have hc : 0 < 2*gamma/a := by positivity
  filter_upwards [source_logstar_doublelog_separation (2*gamma/a) hc,
    eventually_ge_atTop (2:ℝ)] with T H hT
  have hL : 0 < Real.log T := Real.log_pos (by linarith)
  rw [Real.rpow_def_of_pos hL]
  apply Real.exp_le_exp.mpr
  have HH := mul_le_mul_of_nonneg_right H ha.le
  have he : (2*gamma/a)*(sourceLogStar T:ℝ)*a = 2*gamma*(sourceLogStar T:ℝ) := by
    field_simp <;> ring
  rw [he] at HH
  linarith

#print axioms source_logstar_gain_subpower
end
end QuantitativePratt
