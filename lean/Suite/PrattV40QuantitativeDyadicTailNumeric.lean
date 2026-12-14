import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Tactic

namespace QuantitativePratt
open scoped BigOperators
noncomputable section

theorem source_exp_geo_denominator (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) :
    x/2 ≤ 1-Real.exp (-x) := by
  have hE : 1+x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hI := one_div_le_one_div_of_le (show 0 < 1+x by linarith) hE
  have hi : 1/(Real.exp x) = Real.exp (-x) := by rw [Real.exp_neg,one_div]
  rw [hi] at hI
  refine le_trans ?_ (sub_le_sub_left hI 1)
  have hx' : 0 < 1+x := by linarith
  have e : 1-1/(1+x) = x/(1+x) := by field_simp <;> ring
  rw [e]
  apply (le_div_iff₀ hx').mpr
  nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hx1)]

theorem source_dyadic_prime_tail_ratio (R e : ℝ)
    (hR : 0 < R) (he : 0 < e) (he1 : e ≤ 1) (N : ℕ) :
    (∑ j ∈ Finset.range N,(7/5:ℝ)/R*
      (Real.exp (-e*R))*(Real.exp (-e*Real.log 2))^j) ≤
      (28/5:ℝ)*Real.exp (-e*R)/(R*e) := by
  let u := Real.exp (-e*Real.log 2)
  have hlu : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hhu : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hx : 0 < e*Real.log 2 := mul_pos he (by linarith)
  have hx1 : e*Real.log 2 ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hhu he.le]
  have H := source_exp_geo_denominator (e*Real.log 2) hx hx1
  rw [← neg_mul] at H
  change e*Real.log 2/2 ≤ 1-u at H
  have hDen : 0 < 1-u := (by positivity : 0 < e*Real.log 2/2).trans_le H
  have hGeom : (∑ j∈Finset.range N,u^j) ≤ 1/(1-u) := by
    apply (le_div_iff₀ hDen).mpr
    rw [geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg (Real.exp_nonneg _) _)
  have hLow : e/4 ≤ 1-u := by nlinarith [mul_le_mul_of_nonneg_left hlu he.le]
  have hU : (∑ j∈Finset.range N,u^j) ≤ 4/e := by
    refine hGeom.trans ?_
    have H0 := one_div_le_one_div_of_le (by positivity : 0<e/4) hLow
    convert H0 using 1 <;> ring
  rw [← Finset.mul_sum]
  have HH := mul_le_mul_of_nonneg_left hU (by positivity :
    0 ≤ (7/5:ℝ)/R*Real.exp (-e*R))
  exact HH.trans_eq (by ring)

#print axioms source_dyadic_prime_tail_ratio
end
end QuantitativePratt
