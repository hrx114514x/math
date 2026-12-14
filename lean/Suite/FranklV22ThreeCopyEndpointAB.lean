import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
namespace FranklV22ThreeCopyEndpointAB
theorem mixed_branch_reference_capacity (x y : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hy1 : y ≤ 1) (hu : 1/2 ≤ x*y) (hlt : x*y < 1) :
    (1-x)*y/(1-x*y)+(1-y)*(1+2*Real.sqrt (x*(1-x))) ≤ 1 := by
  have hr : 0 ≤ Real.sqrt (x*(1-x)) := Real.sqrt_nonneg _
  have hs := Real.sq_sqrt (mul_nonneg hx (sub_nonneg.mpr hx1))
  have hs' : 2 * Real.sqrt (x*(1-x)) ≤ 1 := by
    by_contra! hc
    have ht := mul_pos (sub_pos.mpr hc) (by linarith : 0 < 2 * Real.sqrt (x*(1-x)) + 1)
    nlinarith [sq_nonneg (x-1/2)]
  have hden : 0 < 1-x*y := by linarith
  have hcoef : 1+2*Real.sqrt (x*(1-x)) ≤ 1/(1-x*y) := by
    calc
      _ ≤ 2 := by linarith
      _ ≤ _ := (le_div_iff₀ hden).mpr (by linarith)
  calc
    _ ≤ (1-x)*y/(1-x*y)+(1-y)*(1/(1-x*y)) :=
      add_le_add_left (mul_le_mul_of_nonneg_left hcoef (sub_nonneg.mpr hy1)) _
    _ = _ := by field_simp [ne_of_gt hden]; ring
theorem aa_sqrt_capacity (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a+b+c ≤ 1/3) : Real.sqrt a+Real.sqrt b+Real.sqrt c ≤ 1 := by
  have hA := Real.sq_sqrt ha
  have hB := Real.sq_sqrt hb
  have hC := Real.sq_sqrt hc
  have hv : (Real.sqrt a+Real.sqrt b+Real.sqrt c)^2 ≤ 1 := by
    nlinarith [sq_nonneg (Real.sqrt a-Real.sqrt b),sq_nonneg (Real.sqrt a-Real.sqrt c),
      sq_nonneg (Real.sqrt b-Real.sqrt c)]
  by_contra! hn
  have hp := mul_pos (sub_pos.mpr hn)
    (by positivity : 0 < Real.sqrt a+Real.sqrt b+Real.sqrt c+1)
  nlinarith
theorem three_atom_domination (a b c r s t : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (h : a/r+b/s+c/t ≤ 1) :
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ A+B+C=1 ∧
      a ≤ A*r ∧ b ≤ B*s ∧ c ≤ C*t := by
  have hA : a/r ≤ 1-b/s-c/t := by linarith
  refine ⟨1-b/s-c/t,b/s,c/t,(div_nonneg ha hr.le).trans hA,
    div_nonneg hb hs.le, div_nonneg hc ht.le, by ring, (div_le_iff₀ hr).mp hA, ?_, ?_⟩
  · rw [div_mul_cancel₀ _ (ne_of_gt hs)]
  · rw [div_mul_cancel₀ _ (ne_of_gt ht)]
theorem literal_ab_reference (x y : ℝ) (hx : 0 < x) (hx1 : x < 1)
    (hy : 0 < y) (hy1 : y < 1) (hu : 1/2 ≤ x*y) :
    let r := 1-x*y
    let s := Real.sqrt x / (Real.sqrt x + Real.sqrt (1-x))
    let t := Real.sqrt (1-x) / (Real.sqrt x + Real.sqrt (1-x))
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ A+B+C=1 ∧
      (1-x)*y ≤ A*r ∧ x*(1-y) ≤ B*s ∧ (1-x)*(1-y) ≤ C*t := by
  dsimp only
  have hxy : x*y < 1 := by nlinarith [mul_pos hx (sub_pos.mpr hy1)]
  have hx' := Real.sqrt_pos.2 hx
  have h1x' := Real.sqrt_pos.2 (sub_pos.mpr hx1)
  have hsum : 0 < Real.sqrt x + Real.sqrt (1-x) := by positivity
  refine three_atom_domination _ _ _ _ _ _ (mul_nonneg (sub_nonneg.mpr hx1.le) hy.le)
    (mul_nonneg hx.le (sub_nonneg.mpr hy1.le))
    (mul_nonneg (sub_nonneg.mpr hx1.le) (sub_nonneg.mpr hy1.le))
    (by linarith) (div_pos hx' hsum) (div_pos h1x' hsum) ?_
  have hr : (1-x)*y/(1-x*y) + x*(1-y)/(Real.sqrt x/(Real.sqrt x+Real.sqrt (1-x))) +
    (1-x)*(1-y)/(Real.sqrt (1-x)/(Real.sqrt x+Real.sqrt (1-x))) =
    (1-x)*y/(1-x*y)+(1-y)*(1+2*Real.sqrt (x*(1-x))) := by
    rw [Real.sqrt_mul hx.le]
    have h1 := Real.sq_sqrt hx.le
    have h2 := Real.sq_sqrt (sub_nonneg.mpr hx1.le)
    have e1 : x*(1-y)/(Real.sqrt x/(Real.sqrt x+Real.sqrt (1-x))) =
        (1-y) * (Real.sqrt x * (Real.sqrt x + Real.sqrt (1-x))) := by
      field_simp [ne_of_gt hx', ne_of_gt hsum]
      linear_combination (norm := ring_nf) -((1-y)*(Real.sqrt x+Real.sqrt (1-x)))*h1
    have e2 : (1-x)*(1-y)/(Real.sqrt (1-x)/(Real.sqrt x+Real.sqrt (1-x))) =
        (1-y) * (Real.sqrt (1-x) * (Real.sqrt x + Real.sqrt (1-x))) := by
      field_simp [ne_of_gt h1x', ne_of_gt hsum]
      linear_combination (norm := ring_nf) -((1-y)*(Real.sqrt x+Real.sqrt (1-x)))*h2
    rw [e1, e2]
    linear_combination (norm := ring_nf) (1-y)*(h1+h2)
  rw [hr]
  exact mixed_branch_reference_capacity x y hx.le hx1.le hy1.le hu hxy
end FranklV22ThreeCopyEndpointAB
#print axioms FranklV22ThreeCopyEndpointAB.mixed_branch_reference_capacity
#print axioms FranklV22ThreeCopyEndpointAB.aa_sqrt_capacity
#print axioms FranklV22ThreeCopyEndpointAB.literal_ab_reference
