import Suite.FranklV22YZB23K6ActualU2FastMidFit
import Suite.FranklV22YZB23K6ActualU2FastFit635To640
import Suite.FranklV22YZB23K6ActualU2FastFit640To645
import Suite.FranklV22YZB23K6ActualU2FastFit655To660
import Suite.FranklV22YZB23K6ActualU2FastFit660To665

namespace FranklV22YZB23K6QuadraticLower
open Real Set
open FranklV22YZB23K6CommonCurvature
set_option maxHeartbeats 1850000

theorem actual_U2_635_665_gt_five {q x : ℝ}
    (Q : q∈Icc (0.635:ℝ) 0.665) (X : |x-q|≤0.012) : (5:ℝ)<U2 q x := by
  by_cases A : q≤(0.640:ℝ)
  · exact FranklV22YZB23K6ActualU2FastFit635To640.actual_K6_offset_U2_gt_five ⟨Q.1,A⟩ X
  by_cases B : q≤(0.645:ℝ)
  · exact FranklV22YZB23K6ActualU2FastFit640To645.actual_K6_offset_U2_gt_five ⟨le_of_not_ge A,B⟩ X
  by_cases C : q≤(0.655:ℝ)
  · exact FranklV22YZB23K6ActualU2FastMidFit.actual_mid_fit_U2_gt_five ⟨le_of_not_ge B,C⟩ X
  by_cases D : q≤(0.660:ℝ)
  · exact FranklV22YZB23K6ActualU2FastFit655To660.actual_K6_offset_U2_gt_five ⟨le_of_not_ge C,D⟩ X
  exact FranklV22YZB23K6ActualU2FastFit660To665.actual_K6_offset_U2_gt_five ⟨le_of_not_ge D,Q.2⟩ X

theorem actual_quadratic_of_U2 {q x c : ℝ}
    (Q : q∈Icc (0.629:ℝ) 0.700) (X : |x-q|<0.012)
    (C : ∀ y : ℝ, |y-q|<0.012 → c≤U2 q y) :
    (c/2)*(x-q)^2≤U q x := by
  let S := Ioo (q-0.012) (q+0.012)
  let f := fun y : ℝ => U q y-(c/2)*(y-q)^2
  let df := fun y : ℝ => U1 q y-c*(y-q)
  have mem : ∀ y : ℝ, y∈S ↔ |y-q|<0.012 := by
    intro y
    change q-0.012<y ∧ y<q+0.012 ↔ _
    rw [abs_lt]
    constructor <;> intro H <;> constructor <;> linarith only [H.1,H.2]
  have hqS : q∈S := (mem q).mpr (by norm_num)
  have hxS : x∈S := (mem x).mpr X
  have FD (y : ℝ) (H : y∈S) : HasDerivAt f (df y) y := by
    have E := (U_deriv Q ((mem y).mp H)).sub
      ((((hasDerivAt_id y).sub_const q).pow 2).const_mul (c/2))
    convert E using 1
    simp [df]
    <;> ring
  have G (y : ℝ) (H : y∈S) : HasDerivAt (deriv f) (U2 q y-c) y := by
    have E : HasDerivAt df (U2 q y-c) y := by
      have M := (U1_deriv Q ((mem y).mp H)).sub
        (((hasDerivAt_id y).sub_const q).const_mul c)
      simpa only [df,id_eq,mul_one] using M
    apply E.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds H.1 H.2] with z Z
    exact (FD z Z).deriv
  have V : ConvexOn ℝ S f := by
    apply convexOn_of_deriv2_nonneg (convex_Ioo _ _)
    · exact fun y Y => (FD y Y).continuousAt.continuousWithinAt
    · exact fun y Y => (FD y (interior_subset Y)).differentiableAt.differentiableWithinAt
    · exact fun y Y => (G y (interior_subset Y)).differentiableAt.differentiableWithinAt
    · intro y Y
      change 0≤deriv (deriv f) y
      rw [(G y (interior_subset Y)).deriv]
      exact sub_nonneg.mpr (C y ((mem y).mp (interior_subset Y)))
  have T := U_contact Q
  have Z : f q=0 := by simp [f,T.1]
  have D : HasDerivAt f 0 q := by simpa [df,T.2] using FD q hqS
  have Y : 0≤f x := by
    rcases lt_trichotomy x q with B|B|B
    · have W := V.slope_le_of_hasDerivAt hxS hqS B D
      rw [slope_def_field,Z] at W
      linarith only [(div_le_iff₀ (sub_pos.mpr B)).mp W]
    · simp only [B,Z,le_refl]
    · have W := V.le_slope_of_hasDerivAt hqS hxS B D
      rw [slope_def_field,Z] at W
      linarith only [(le_div_iff₀ (sub_pos.mpr B)).mp W]
  exact sub_nonneg.mp Y

theorem actual_K6_quadratic_lower_mid {q x : ℝ}
    (Q : q∈Icc (0.635:ℝ) 0.665) (X : |x-q|<0.012) :
    (5/2:ℝ)*(x-q)^2 ≤ U q x :=
  actual_quadratic_of_U2 ⟨by linarith [Q.1],by linarith [Q.2]⟩ X
    (fun y H => (actual_U2_635_665_gt_five Q H.le).le)

end FranklV22YZB23K6QuadraticLower
#print axioms FranklV22YZB23K6QuadraticLower.actual_quadratic_of_U2
#print axioms FranklV22YZB23K6QuadraticLower.actual_K6_quadratic_lower_mid
