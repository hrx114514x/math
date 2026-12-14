import Mathlib.Tactic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace FranklScalarTwo

/-- Small-visibility branch for two ordered rows. -/
theorem small_square (x y c : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hc : 0 ≤ c) (hb : c ≤ 1/2) :
    x*y ≤ (max x (y+c*x))^2*(1-c) := by
  have hMc : x ≤ max x (y+c*x) := le_max_left _ _
  have hMy : y+c*x ≤ max x (y+c*x) := le_max_right _ _
  have h1 : 0 ≤ 1-c := by linarith
  by_cases h : y ≤ (1-c)*x
  · calc
      x*y ≤ x*((1-c)*x) := mul_le_mul_of_nonneg_left h hx.le
      _ = x^2*(1-c) := by ring
      _ ≤ _ := by gcongr
  · have h' : 0 ≤ y-(1-c)*x := by linarith
    have h'' : 0 ≤ (1-c)*y-c^2*x := by
      have hcc : c ≤ 1-c := by linarith
      have hs : c^2 ≤ (1-c)^2 := by gcongr
      nlinarith [mul_nonneg h' h1, mul_nonneg (sub_nonneg.mpr hs) hx.le]
    have key := mul_nonneg h' h''
    have hxy : x*y ≤ (y+c*x)^2*(1-c) := by nlinarith
    exact hxy.trans (by gcongr)

/-- In the large-visibility branch, log(2 √c) is at least c log 2. -/
theorem large_log (c : ℝ) (hc : 1/2 ≤ c) (hb : c ≤ 1) :
    (2*c-2)*Real.log 2 ≤ Real.log c := by
  have h₀ : (0:ℝ) < 1/2 := by norm_num
  have h₁ : (0:ℝ) < 1 := by norm_num
  have ha : 0 ≤ 2-2*c := by linarith
  have hh : 0 ≤ 2*c-1 := by linarith
  have hs : (2-2*c)+(2*c-1)=1 := by ring
  have h := strictConcaveOn_log_Ioi.concaveOn.2 h₀ h₁ ha hh hs
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero] at h
  have he : (2-2*c)*(1/2)+(2*c-1)*1=c := by ring
  rw [he, Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at h
  linarith

/-- Full m=2 case of the non-linear scalar bound in chains/exact.md, Lemma 2.
The coefficient convention at c=1 is treated separately. -/
theorem scalar_two (x y c : ℝ) (hx : 0 < x) (hy : 0 < y)
    (_horder : y ≤ x) (hc : 0 ≤ c) (hb : c ≤ 1) :
    (Real.log x + Real.log y) / 2 +
      (if c = 1 then Real.log 2 * c
       else min (Real.log 2 * c) (- Real.log (1-c) / 2)) ≤
      Real.log (max x (y+c*x)) := by
  let M := max x (y+c*x)
  have hM : 0 < M := hx.trans_le (le_max_left _ _)
  by_cases hsmall : c ≤ 1/2
  · have hnc : c ≠ 1 := by linarith
    have h1 : 0 < 1-c := by linarith
    have h := Real.log_le_log (mul_pos hx hy) (small_square x y c hx hy hc hsmall)
    rw [Real.log_mul hx.ne' hy.ne',
        Real.log_mul (by positivity : M^2 ≠ 0) h1.ne', Real.log_pow] at h
    rw [if_neg hnc]
    have hmin := min_le_right (Real.log 2*c) (-Real.log (1-c)/2)
    change _ ≤ Real.log M
    push_cast at h
    linarith
  · push_neg at hsmall
    have hpos : 0 < c := by linarith
    have hsum : 0 ≤ y+c*x := by positivity
    have hm : y+c*x ≤ M := le_max_right _ _
    have hmain : 4*c*(x*y) ≤ M^2 := by
      have hsq : (y+c*x)^2 ≤ M^2 := by gcongr
      nlinarith [sq_nonneg (y-c*x)]
    have hlog := Real.log_le_log (by positivity : (0:ℝ)<4*c*(x*y)) hmain
    rw [Real.log_mul (by positivity : 4*c ≠ 0) (mul_ne_zero hx.ne' hy.ne'),
        Real.log_mul (by norm_num : (4:ℝ)≠0) hpos.ne',
        Real.log_mul hx.ne' hy.ne', Real.log_pow] at hlog
    have hl4 : Real.log 4 = 2*Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
    rw [hl4] at hlog
    push_cast at hlog
    have hlin := large_log c hsmall.le hb
    have hle :
       (if c = 1 then Real.log 2*c
        else min (Real.log 2*c) (-Real.log (1-c)/2)) ≤ Real.log 2*c := by
      split
      · exact le_rfl
      · apply min_le_left
    change _ ≤ Real.log M
    nlinarith

end FranklScalarTwo

#print axioms FranklScalarTwo.scalar_two
