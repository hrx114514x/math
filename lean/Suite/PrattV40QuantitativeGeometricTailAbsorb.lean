import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

namespace QuantitativePratt
open Filter
noncomputable section

/-- Final numerical absorption in §6, uniform for all h≥n^5 and
all block clocks at most n². The n² union factor and the earlier
deficiency prefactor are both retained. -/
theorem geometric_stage_absorbs_both_tails (C c : ℝ) (hC : 0 ≤ C) (hc : 0 < c) :
    ∀ᶠ n : ℝ in atTop, ∀ h A b : ℝ, n^5 ≤ h → 0 < A → A ≤ n^2 → 0 < b → b ≤ n^2 →
      C*Real.exp (-(c*h/A)) + b*Real.exp (-(c*h/b)) ≤ Real.exp (-(h/n^5)) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop C,
    eventually_ge_atTop (4/c)] with n hn hnC hnc
  intro h A b hh hA hNA hb hNb
  have hn0 : 0 < n := by linarith
  have hNs : n ≤ n^2 := by nlinarith
  have hNh : 0 ≤ h := (pow_nonneg hn0.le 5).trans hh
  have hmain : 4*n^2 ≤ c*h/n^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hn0)).2
    have hcn : 4 ≤ c*n := by
      have H := (div_le_iff₀ hc).mp hnc
      linarith [show n*c = c*n by ring]
    have H := mul_le_mul_of_nonneg_right hcn (pow_nonneg hn0.le 4)
    have He := mul_le_mul_of_nonneg_left hh hc.le
    nlinarith only [H,He]
  have hr : h/n^5 ≤ (c*h/n^2)/2 := by
    have hcn : 4 ≤ c*n := by
      have H := (div_le_iff₀ hc).mp hnc
      linarith [show n*c = c*n by ring]
    have hn3 : n ≤ n^3 := by
      conv_lhs => rw [← pow_one n]
      exact pow_le_pow_right₀ hn (by decide)
    have hC3 : 2 ≤ c*n^3 := by
      linarith [mul_le_mul_of_nonneg_left hn3 hc.le]
    have hh' := mul_le_mul_of_nonneg_right hC3 hNh
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2
    apply (le_div_iff₀ (sq_pos_of_pos hn0)).2
    rw [show h/n^5*2*n^2 = 2*h/n^3 by
      field_simp [hn0.ne'] <;> ring]
    apply (div_le_iff₀ (pow_pos hn0 3)).2
    nlinarith only [hh']
  have hrate (x : ℝ) (hx : 0 < x) (hNx : x ≤ n^2) :
      Real.exp (-(c*h/x)) ≤ Real.exp (-(c*h/n^2)) :=
    Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left (by positivity) hx hNx))
  have hcost : C+b ≤ Real.exp (2*n^2) := by
    have H := Real.add_one_le_exp (2*n^2)
    linarith
  calc
    _ ≤ C*Real.exp (-(c*h/n^2)) + b*Real.exp (-(c*h/n^2)) :=
      add_le_add (mul_le_mul_of_nonneg_left (hrate A hA hNA) hC)
        (mul_le_mul_of_nonneg_left (hrate b hb hNb) hb.le)
    _ = (C+b)*Real.exp (-(c*h/n^2)) := (add_mul ..).symm
    _ ≤ Real.exp (2*n^2)*Real.exp (-(c*h/n^2)) :=
      mul_le_mul_of_nonneg_right hcost (by positivity)
    _ = Real.exp (2*n^2-(c*h/n^2)) := by rw [Real.exp_sub, Real.exp_neg]; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

#print axioms geometric_stage_absorbs_both_tails
end
end QuantitativePratt
