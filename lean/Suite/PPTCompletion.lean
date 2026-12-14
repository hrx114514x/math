import Mathlib.Tactic

namespace PPTCompletion

/-- Scalar Schur-complement lower bound used for the positive completion. -/
theorem schur_bound (a b c u v : ℝ) (ha : 0 < a)
    (hc : b^2 / a ≤ c) :
    0 ≤ a*u^2 - 2*b*u*v + c*v^2 := by
  have hm : 0 ≤ (a*u-b*v)^2 / a := div_nonneg (sq_nonneg _) ha.le
  have hn : 0 ≤ (c-b^2/a)*v^2 := mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg _)
  have he : a*u^2 - 2*b*u*v + c*v^2 =
      (a*u-b*v)^2 / a + (c-b^2/a)*v^2 := by
    field_simp
    ring
  rw [he]
  exact add_nonneg hm hn

/-- Substitution of the manuscript's (t^3) and (Mt^{-3}\lambda) scales.
The hypothesis on (t) makes explicit how small the parameter must be. -/
theorem scaled_completion (t M lam N u v : ℝ) (ht : 0 < t)
    (hM : N^2 + 1 ≤ M*lam) (hsmall : N*t^3 ≤ 1) :
    0 ≤ t^3*u^2 - 2*N*u*v + (M*lam / t^3 - N)*v^2 := by
  apply schur_bound
  · positivity
  have ha : 0 < t^3 := pow_pos ht _
  have h : N^2 + N*t^3 ≤ M*lam := by linarith
  rw [le_sub_iff_add_le]
  calc N^2/t^3 + N = (N^2 + N*t^3)/t^3 := by
         field_simp
       _ ≤ M*lam/t^3 := (div_le_div_iff_of_pos_right ha).mpr h

#print axioms scaled_completion
end PPTCompletion
