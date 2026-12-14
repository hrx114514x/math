import Suite.FranklV22YZLateAllowance136NearDiagonalBClosedFull
import Suite.FranklV22YZLateAllowance136Wide66ToFittedQUpperOne
import Suite.FranklV22YZLateS30RightTo90

namespace FranklV22YZLateAllowance136Near82ToQAllSortedB
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandB)
open FranklV22YZLateAllowance136WideUpperToOne (wholeUpperY)
open FranklV22YZLateActualFittedEndpointDispatch (actual_fitted_rate_between)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

theorem actual_136_B_near82_to_q_all_sorted {q x y w : ℝ}
    (Q : Holds qBandB q) (L : (0.82:ℝ)≤x) (XY : x≤y) (Y1 : y≤1)
    (W : w∈Icc (0:ℝ) 1) (F : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileB x y w := by
  rcases le_total (0.90:ℝ) y with High|Low
  · have H : Holds wholeUpperY y := by
      simpa only [Holds,wholeUpperY,Rat.cast_ofScientific,Rat.cast_one] using And.intro High Y1
    exact FranklV22YZLateAllowance136Wide66ToFittedQUpperOne.actual_136_B_upper_66_to_fitted_q_to_one
      Q ((by norm_num : (0.66:ℝ)≤0.82).trans L) XY H W F
  · have QB : q∈Icc (0.856:ℝ) 0.8595 := by
      simpa only [Holds,qBandB,Rat.cast_ofScientific] using Q
    have X0 : x∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.82).trans_le L,XY.trans Y1⟩
    have Y0 : y∈Ioc (0:ℝ) 1 := ⟨X0.1.trans_le XY,Y1⟩
    have Q0 : q∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.856).trans_le QB.1,
      QB.2.trans (by norm_num)⟩
    have Z := actual_fitted_rate_between X0 Y0 Q0 XY W F
    rcases le_total x (0.85:ℝ) with Left|Right
    · have XX : Holds FranklV22YZLateAllowance136NearDiagonal.nearX x := by
        simpa only [Holds,FranklV22YZLateAllowance136NearDiagonal.nearX,Rat.cast_ofScientific]
          using And.intro L Left
      have YY : Holds FranklV22YZLateAllowance136NearDiagonalBClosedFull.wholeY y := by
        simpa only [Holds,FranklV22YZLateAllowance136NearDiagonalBClosedFull.wholeY,Rat.cast_ofScientific,Rat.cast_one]
          using And.intro (QB.1.trans Z.2) Y1
      exact FranklV22YZLateAllowance136NearDiagonalBClosedFull.original_136_B_near_diagonal_closed_full Q XX YY W F
    · exact FranklV22YZLateS30RightTo90.actual_profileB_right_to90 ⟨Right,Z.1.trans QB.2⟩ XY Low Q W F
#print axioms actual_136_B_near82_to_q_all_sorted
end FranklV22YZLateAllowance136Near82ToQAllSortedB
