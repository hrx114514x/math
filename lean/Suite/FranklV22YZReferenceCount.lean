import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
open scoped BigOperators
namespace FranklV22YZReferenceCount
theorem reference_count_balance (m a L lam G jp jo db B C M K D : ℝ) (j : ℕ)
    (ha : 0 < a)
    (hC : C = m * (L - ((j : ℝ) - 1) * lam + G + jp) + jo + db)
    (hgibbs : a * C = M + 2 * j * D - ((j : ℝ) - 1) * K + G - B) :
    M + 2*j*D + ((j:ℝ)-1)*lam =
      a*L + ((j:ℝ)-1)*K + B + a*((m-1)*L + ((1/a)-m)*(((j:ℝ)-1)*lam-G) + m*jp+jo+db) := by
  calc
    _ = a*C + ((j:ℝ)-1)*K - G + B + ((j:ℝ)-1)*lam := by linarith only [hgibbs]
    _ = _ := by rw [hC]; field_simp [ne_of_gt ha]; ring
theorem count_remainder_nonneg (m a L gap jp jo db B : ℝ)
    (hm : 1 ≤ m) (ha : 0 ≤ a) (ham : m ≤ 1/a)
    (hL : 0 ≤ L) (hgap : 0 ≤ gap) (hjp : 0 ≤ jp)
    (hjo : 0 ≤ jo) (hdb : 0 ≤ db) (hB : 0 ≤ B) :
    0 ≤ B + a*((m-1)*L + ((1/a)-m)*gap + m*jp+jo+db) := by
  have hm0 : 0 ≤ m := by linarith
  exact add_nonneg hB (mul_nonneg ha (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (sub_nonneg.mpr hm) hL) (mul_nonneg (sub_nonneg.mpr ham) hgap))
    (mul_nonneg hm0 hjp)) hjo) hdb))
theorem actual_count_gibbs {ι : Type*} [Fintype ι] (p q f : ι → ℝ) (Z : ℝ)
    (hZ : 0 < Z) (hp : ∑ i, p i = 1)
    (hq : ∀ i, p i ≠ 0 → 0 < q i)
    (hf : ∀ i, p i ≠ 0 → 0 < f i) :
    (∑ i, p i * Real.log (f i)) =
      Real.log Z + (∑ i, p i * (Real.log (p i) - Real.log (q i))) -
        (∑ i, p i * (Real.log (p i) - Real.log (q i * f i / Z))) := by
  have h : ∀ i : ι, p i * Real.log (f i) = p i * Real.log Z +
      p i * (Real.log (p i) - Real.log (q i)) -
      p i * (Real.log (p i) - Real.log (q i * f i / Z)) := by
    intro i
    by_cases hi : p i = 0
    · simp [hi]
    · rw [Real.log_div (mul_ne_zero (ne_of_gt (hq i hi)) (ne_of_gt (hf i hi))) (ne_of_gt hZ),
          Real.log_mul (ne_of_gt (hq i hi)) (ne_of_gt (hf i hi))]
      ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hp, one_mul]
end FranklV22YZReferenceCount
#print axioms FranklV22YZReferenceCount.reference_count_balance
#print axioms FranklV22YZReferenceCount.count_remainder_nonneg
#print axioms FranklV22YZReferenceCount.actual_count_gibbs
