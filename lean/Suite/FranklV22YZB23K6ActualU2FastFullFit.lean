import Suite.FranklV22YZB23K6ActualU2FastFit629To635
import Suite.FranklV22YZB23K6ActualU2FastFit635To640
import Suite.FranklV22YZB23K6ActualU2FastFit640To645
import Suite.FranklV22YZB23K6ActualU2FastMidFit
import Suite.FranklV22YZB23K6ActualU2FastFit655To660
import Suite.FranklV22YZB23K6ActualU2FastFit660To665
import Suite.FranklV22YZB23K6ActualU2FastFit665To670
import Suite.FranklV22YZB23K6ActualU2FastFit670To675
import Suite.FranklV22YZB23K6ActualU2FastFit675To680
import Suite.FranklV22YZB23K6ActualU2FastFit680To685
import Suite.FranklV22YZB23K6ActualU2FastFit685To690
import Suite.FranklV22YZB23K6ActualU2FastFit690To695
import Suite.FranklV22YZB23K6ActualU2FastFit695To700
import Suite.FranklV22YZB23K6QuadraticLower

namespace FranklV22YZB23K6ActualU2FastFullFit
open Set
open FranklV22YZB23K6CommonCurvature (U U2 actual_U_second)
open FranklV22YZB23K6QuadraticLower (actual_quadratic_of_U2)

theorem actual_full_fit_U2_gt_five {q x : ℝ}
    (Q : q∈Icc (0.629:ℝ) 0.700) (X : |x-q|≤0.012) : (5:ℝ)<U2 q x := by
  by_cases H0 : q≤(0.635:ℝ)
  · exact FranklV22YZB23K6ActualU2FastFit629To635.actual_K6_offset_U2_gt_five ⟨Q.1,H0⟩ X
  by_cases H1 : q≤(0.640:ℝ)
  · exact FranklV22YZB23K6ActualU2FastFit635To640.actual_K6_offset_U2_gt_five ⟨le_of_not_ge H0,H1⟩ X
  by_cases H2 : q≤(0.645:ℝ)
  · exact FranklV22YZB23K6ActualU2FastFit640To645.actual_K6_offset_U2_gt_five ⟨le_of_not_ge H1,H2⟩ X
  by_cases H3 : q≤(0.655:ℝ)
  · exact FranklV22YZB23K6ActualU2FastMidFit.actual_mid_fit_U2_gt_five ⟨le_of_not_ge H2,H3⟩ X
  by_cases H4 : q≤(0.660:ℝ)
  · exact FranklV22YZB23K6ActualU2FastFit655To660.actual_K6_offset_U2_gt_five ⟨le_of_not_ge H3,H4⟩ X
  by_cases H5 : q≤(0.665:ℝ)
  · exact FranklV22YZB23K6ActualU2FastFit660To665.actual_K6_offset_U2_gt_five ⟨le_of_not_ge H4,H5⟩ X
  by_cases H6 : q≤(0.670:ℝ)
  · exact FranklV22YZB23K6ActualU2FastFit665To670.actual_K6_offset_U2_gt_five ⟨le_of_not_ge H5,H6⟩ X
  by_cases H7 : q≤(0.675:ℝ)
  · exact FranklV22YZB23K6ActualU2FastFit670To675.actual_K6_offset_U2_gt_five ⟨le_of_not_ge H6,H7⟩ X
  by_cases H8 : q≤(0.680:ℝ)
  · exact FranklV22YZB23K6ActualU2FastFit675To680.actual_K6_offset_U2_gt_five ⟨le_of_not_ge H7,H8⟩ X
  by_cases H9 : q≤(0.685:ℝ)
  · exact FranklV22YZB23K6ActualU2FastFit680To685.actual_K6_offset_U2_gt_five ⟨le_of_not_ge H8,H9⟩ X
  by_cases H10 : q≤(0.690:ℝ)
  · exact FranklV22YZB23K6ActualU2FastFit685To690.actual_K6_offset_U2_gt_five ⟨le_of_not_ge H9,H10⟩ X
  by_cases H11 : q≤(0.695:ℝ)
  · exact FranklV22YZB23K6ActualU2FastFit690To695.actual_K6_offset_U2_gt_five ⟨le_of_not_ge H10,H11⟩ X
  exact FranklV22YZB23K6ActualU2FastFit695To700.actual_K6_offset_U2_gt_five ⟨le_of_not_ge H11,Q.2⟩ X

theorem actual_K6_full_fit_curvature_gt_five {q x : ℝ}
    (Q : q∈Icc (0.629:ℝ) 0.700) (X : |x-q|<0.012) :
    (5:ℝ)<deriv (deriv (U q)) x := by
  rw [(actual_U_second Q X).deriv]
  exact actual_full_fit_U2_gt_five Q X.le

theorem actual_K6_full_fit_quadratic_lower {q x : ℝ}
    (Q : q∈Icc (0.629:ℝ) 0.700) (X : |x-q|<0.012) :
    (5/2:ℝ)*(x-q)^2 ≤ U q x :=
  actual_quadratic_of_U2 Q X (fun y H => (actual_full_fit_U2_gt_five Q H.le).le)

end FranklV22YZB23K6ActualU2FastFullFit
#print axioms FranklV22YZB23K6ActualU2FastFullFit.actual_K6_full_fit_curvature_gt_five
#print axioms FranklV22YZB23K6ActualU2FastFullFit.actual_K6_full_fit_quadratic_lower
