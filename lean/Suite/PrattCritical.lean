import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! Exact threshold calculation for the variational rate in
supplements/pratt/pressure/critical.tex, section 1. This identifies the point
at which ct − exp(t) can be positive on 0 ≤ t ≤ l. It does not prove that this
variational rate is the asymptotic upper-tail rate, or prove Hypothesis P. -/
namespace Pratt

noncomputable def criticalSlope (l : ℝ) : ℝ :=
  if l ≤ 1 then Real.exp l / l else Real.exp 1

theorem exp_ratio_bound {l t : ℝ} (hl₀ : 0 < l) (hl₁ : l ≤ 1)
    (ht : t ≤ l) : (Real.exp l / l) * t ≤ Real.exp t := by
  have h₀ : t / l ≤ (t - l) + 1 := by
    apply (div_le_iff₀ hl₀).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hl₁) (sub_nonneg.mpr ht)]
  calc
    (Real.exp l / l) * t = (t / l) * Real.exp l := by ring
    _ ≤ Real.exp (t - l) * Real.exp l :=
      mul_le_mul_of_nonneg_right (h₀.trans (Real.add_one_le_exp (t - l))) (Real.exp_pos l).le
    _ = Real.exp t := by rw [← Real.exp_add]; ring_nf

theorem exp_global_tangent (t : ℝ) : Real.exp 1 * t ≤ Real.exp t := by
  have hh : t ≤ Real.exp (t-1) := by linarith [Real.add_one_le_exp (t - 1)]
  calc
    Real.exp 1 * t ≤ Real.exp 1 * Real.exp (t-1) :=
      mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le
    _ = Real.exp t := by rw [← Real.exp_add]; ring_nf

/-- Exact break point for the positivity of the draft's variational objective,
for every strictly positive finite l. -/
theorem criticalSlope_iff {l c : ℝ} (hl : 0 < l) :
    (∃ t : ℝ, 0 ≤ t ∧ t ≤ l ∧ Real.exp t < c * t) ↔ criticalSlope l < c := by
  unfold criticalSlope
  split_ifs with hsmall
  · constructor
    · rintro ⟨t, ht₀, htl, ht⟩
      by_contra! hc
      exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hc ht₀).trans (exp_ratio_bound hl hsmall htl))) ht
    · intro hc
      exact ⟨l, hl.le, le_rfl, (div_lt_iff₀ hl).mp hc⟩
  · constructor
    · rintro ⟨t, ht₀, _htl, ht⟩
      by_contra! hc
      exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hc ht₀).trans (exp_global_tangent t))) ht
    · intro hc
      exact ⟨1, zero_le_one, le_of_lt (lt_of_not_ge hsmall), by simpa using hc⟩

theorem criticalSlope_zero (c : ℝ) :
    ¬ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 0 ∧ Real.exp t < c*t := by
  rintro ⟨t, h₁, h₂, h₃⟩
  have ht : t = 0 := le_antisymm h₂ h₁
  norm_num [ht] at h₃

/-- No upper restriction corresponds to the l=∞ case. -/
theorem criticalSlope_unbounded (c : ℝ) :
    (∃ t : ℝ, 0 ≤ t ∧ Real.exp t < c*t) ↔ Real.exp 1 < c := by
  constructor
  · rintro ⟨t, ht₀, ht⟩
    by_contra! hc
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hc ht₀).trans (exp_global_tangent t))) ht
  · intro hc
    exact ⟨1, zero_le_one, by simpa using hc⟩

#print axioms criticalSlope_iff
#print axioms criticalSlope_zero
#print axioms criticalSlope_unbounded
end Pratt
