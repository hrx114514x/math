import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

namespace QuantitativePratt
open Filter
noncomputable section

/-- Polynomially many tested lengths and starting residue clocks do
not cost the actual exponential old-deficiency row bound. -/
theorem source_deficiency_clock_union_absorbed (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℝ in atTop, ∀ h A : ℝ, n^5 ≤ h → 0 < A → A ≤ n^2 →
      n^3*Real.exp (-(c*h/A)) ≤ Real.exp (-((c/2)*h/A)) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (6/c)] with n hn hnc
  intro h A hh hA hNA
  have hn' : 0 < n := by linarith
  have h3 : n^3 ≤ h/A := by
    apply (le_div_iff₀ hA).2
    have H := mul_le_mul_of_nonneg_left hNA (pow_nonneg hn'.le 3)
    exact (H.trans_eq (by ring)).trans hh
  have hc1 : 6 ≤ c*n := by
    have H := (div_le_iff₀ hc).mp hnc
    linarith [show n*c = c*n by ring]
  have hc3 : c*n ≤ c*n^2 :=
    mul_le_mul_of_nonneg_left (by nlinarith : n ≤ n^2) hc.le
  have hExp : 3*Real.log n ≤ (c/2)*(h/A) := by
    calc
      _ ≤ 3*n := by linarith [Real.log_le_sub_one_of_pos hn']
      _ ≤ (c/2)*n^3 := by nlinarith [mul_le_mul_of_nonneg_right (hc1.trans hc3) hn'.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have he : n^3 = Real.exp ((3:ℕ)*Real.log n) := by
    rw [Real.exp_nat_mul,Real.exp_log hn']
  rw [he,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  push_cast
  calc
    _ ≤ (c/2)*(h/A) + -(c*h/A) := add_le_add_right hExp _
    _ = _ := by ring

#print axioms source_deficiency_clock_union_absorbed
end
end QuantitativePratt

