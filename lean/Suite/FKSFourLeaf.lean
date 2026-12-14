import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Real-variable inequalities in the four-leaf case of the FKS manuscript
(Section "Residual estimates for stars"). No decision procedure computes
over the reals; each bound is symbolic and checks the whole interval. -/
namespace LeanSuite.FKSFourLeaf

noncomputable def envelope (u w : ℝ) : ℝ :=
  2*u/3+(9/14)*(2/3-u)*(13/21-(25/126)*u)
    +(1/3+3/13)*w-1/3-(49/78)*u*w-3*w^2

theorem low_u (u w : ℝ) (hu : u ≤ 1/3) :
    envelope u w-u^2/4 ≤ -319511/32196528 := by
  have hp := mul_nonneg (sub_nonneg.mpr hu)
    (show 0 ≤ 445784-320399*(u+1/3) by linarith)
  calc
    _ = -(320399*u^2-445784*u+148496)/3577392
        -3*(w-(44-49*u)/468)^2 := by unfold envelope; ring
    _ ≤ -(320399*u^2-445784*u+148496)/3577392 := by
      nlinarith [sq_nonneg (w-(44-49*u)/468)]
    _ ≤ _ := by nlinarith

theorem few_low_rank_coverers (u w : ℝ) (hlo : 1/3 ≤ u) (hhi : u ≤ 2/3) :
    envelope u w-u*(1/3-w)+(3/4)*(1/3-w)^2 ≤ -99485/6036849 := by
  have hp := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
  have hu : u^2 ≤ u-2/9 := by nlinarith
  calc
    _ = (191717*u^2-193667*u+21146)/1341522
        -(9/4)*(w-(29*u+5)/351)^2 := by unfold envelope; ring
    _ ≤ (191717*u^2-193667*u+21146)/1341522 := by
      nlinarith [sq_nonneg (w-(29*u+5)/351)]
    _ ≤ (191717*(u-2/9)-193667*u+21146)/1341522 := by linarith
    _ ≤ _ := by linarith

theorem all_four_low_rank (u w : ℝ) (hu : u ≤ 2/3) :
    envelope u w-u^2/4-(1/3-w)/160 ≤ -712391/4205260800 := by
  have hp := mul_nonneg (sub_nonneg.mpr hu)
    (show 0 ≤ 2838035360-2050553600*(u+2/3) by linarith)
  calc
    _ = -(2050553600*u^2-2838035360*u+984544991)/22895308800
        -3*(w-(3559-3920*u)/37440)^2 := by unfold envelope; ring
    _ ≤ -(2050553600*u^2-2838035360*u+984544991)/22895308800 := by
      nlinarith [sq_nonneg (w-(3559-3920*u)/37440)]
    _ ≤ _ := by nlinarith

theorem two_leaves_overlap (u w : ℝ) (h : 0 ≤ u) (hu : u ≤ 2/3) (hw : 0 ≤ w) :
    envelope u w-u^2/4 ≤ (1/3+(3:ℝ)/13)*w := by
  have hp := mul_nonneg (show 0 ≤ 2-3*u by linarith) (show 0 ≤ 5-6*u by linarith)
  have hcross := mul_nonneg h hw
  calc
    _ = (1/3+(3:ℝ)/13)*w-(2-3*u)*(5-6*u)/147-(49/78)*u*w-3*w^2 := by
      unfold envelope
      ring
    _ ≤ _ := by nlinarith [sq_nonneg w]

#print axioms low_u
#print axioms few_low_rank_coverers
#print axioms all_four_low_rank
end LeanSuite.FKSFourLeaf
