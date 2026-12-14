import Suite.MatroidVarianceFinish
import Mathlib.Algebra.BigOperators.Field

namespace MatroidBounds
open scoped BigOperators
variable {E : Type} [Fintype E] [DecidableEq E]

/-- The exceptional-mass estimate in Part I, Eq. (7), derived from the
    actual per-element coordinates and the exceptional support mass bound. -/
theorem exception_variance (x : E → ℝ) (I : Finset E) (k D : ℝ)
    (hk : 1 ≤ k) (hD : 0 ≤ D) (hx : ∀ e, 0 ≤ x e)
    (hI : (∑ e ∈ I, x e) ≤ 2*D) :
    (∑ e ∈ I, x e * (1-(k-1)*x e)) ≤
      2*D/k + (k-1)/k*Real.sqrt (2*D*(∑ e : E, (k*x e-1)^2)/k) := by
  let w (e : E) := max (1-k*x e) 0
  let V : ℝ := ∑ e : E, (k*x e-1)^2
  have hk0 : 0 < k := by linarith
  have hr : 0 ≤ (k-1)/k := div_nonneg (by linarith) hk0.le
  have hw (e : E) : 0 ≤ w e := le_max_right _ _
  have hV : 0 ≤ V := Finset.sum_nonneg fun e _ => sq_nonneg _
  have hwV : (∑ e ∈ I, (w e)^2) ≤ V := calc
    _ ≤ ∑ e ∈ I, (k*x e-1)^2 := by
      apply Finset.sum_le_sum
      intro e _
      by_cases he : 0 ≤ 1-k*x e
      · rw [show w e = 1-k*x e from max_eq_left he]
        exact le_of_eq (by ring)
      · rw [show w e = 0 from max_eq_right (le_of_not_ge he),zero_pow (by decide)]
        exact sq_nonneg _
    _ ≤ V := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
      (fun e _ _ => sq_nonneg _)
  have hpoint (e : E) : x e * w e ≤ Real.sqrt (x e/k) * w e := by
    by_cases he : 0 ≤ 1-k*x e
    · have hel : x e ≤ 1/k := (le_div_iff₀ hk0).mpr (by rw [mul_comm]; linarith)
      have hsq : (x e)^2 ≤ x e/k := calc
        _ = x e*x e := by ring
        _ ≤ x e*(1/k) := mul_le_mul_of_nonneg_left hel (hx e)
        _ = _ := by ring
      exact mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le hsq) (hw e)
    · rw [show w e = 0 from max_eq_right (le_of_not_ge he),mul_zero,mul_zero]
  have hsq (e : E) : (Real.sqrt (x e/k))^2 = x e/k :=
    Real.sq_sqrt (div_nonneg (hx e) hk0.le)
  have hCS : (∑ e ∈ I, Real.sqrt (x e/k) * w e) ≤
      Real.sqrt ((∑ e ∈ I, x e)/k) * Real.sqrt (∑ e ∈ I, (w e)^2) := by
    simpa only [hsq, ← Finset.sum_div] using
      Real.sum_mul_le_sqrt_mul_sqrt I (fun e => Real.sqrt (x e/k)) w
  have hws : (∑ e ∈ I, x e*w e) ≤ Real.sqrt (2*D*V/k) := calc
    _ ≤ ∑ e ∈ I, Real.sqrt (x e/k) * w e := Finset.sum_le_sum (fun e _ => hpoint e)
    _ ≤ Real.sqrt ((∑ e ∈ I, x e)/k) * Real.sqrt (∑ e ∈ I, (w e)^2) := hCS
    _ ≤ Real.sqrt (2*D/k) * Real.sqrt V := by
      exact mul_le_mul (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hI hk0.le))
        (Real.sqrt_le_sqrt hwV) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [← Real.sqrt_mul (div_nonneg (by positivity) hk0.le)]
      congr 1
      ring
  calc
    _ = ∑ e ∈ I, (x e/k + (k-1)/k*(x e*(1-k*x e))) := by
      apply Finset.sum_congr rfl
      intro e _
      field_simp [hk0.ne'] <;> ring
    _ ≤ ∑ e ∈ I, (x e/k + (k-1)/k*(x e*w e)) := by
      apply Finset.sum_le_sum
      intro e _
      exact add_le_add_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_max_left _ _) (hx e)) hr) _
    _ = (∑ e ∈ I, x e)/k + (k-1)/k*(∑ e ∈ I, x e*w e) := by
      rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum]
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_right hI hk0.le) (mul_le_mul_of_nonneg_left hws hr)

#print axioms exception_variance
end MatroidBounds
