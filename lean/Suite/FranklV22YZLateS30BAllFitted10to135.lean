import Suite.FranklV22YZLateS30SmallUpperB100135Closed
import Suite.FranklV22YZLateAllowance136AllSmallThrough94
namespace FranklV22YZLateS30BAllFitted10to135
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandB)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZLateActualFittedEndpointDispatch (actual_fitted_rate_between)
open FranklV22YZEarlyTangent (A0)

theorem actual_136_B_all_fitted_10_to135 {x y q w : ℝ}
    (Q : Holds qBandB q) (X : x∈Icc (0.10:ℝ) 0.135)
    (XY : x≤y) (Y1 : y≤1) (W : w∈Icc (0:ℝ) 1)
    (FIT : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileB x y w := by
  have LX : 0<x := (by norm_num : (0:ℝ)<0.10).trans_le X.1
  have X0 : x∈Ioc (0:ℝ) 1 := ⟨LX,XY.trans Y1⟩
  have Y0 : y∈Ioc (0:ℝ) 1 := ⟨LX.trans_le XY,Y1⟩
  have QB : q∈Icc (0.856:ℝ) 0.8595 := by
    simpa only [Holds,qBandB,Rat.cast_ofScientific] using Q
  have Q0 : q∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.856).trans_le QB.1,
    QB.2.trans (by norm_num)⟩
  have QY := (actual_fitted_rate_between X0 Y0 Q0 XY W FIT).2
  by_cases T : y≤(0.94:ℝ)
  · exact FranklV22YZLateAllowance136AllSmallThrough94.actual_B_all_x_to_20_q_through94 Q LX
      (X.2.trans (by norm_num)) QY T W FIT
  · exact FranklV22YZLateS30SmallUpperB100135Closed.actual_small_upper_B_closed
      X ⟨(lt_of_not_ge T).le,Y1⟩ Q W FIT

end FranklV22YZLateS30BAllFitted10to135
#print axioms FranklV22YZLateS30BAllFitted10to135.actual_136_B_all_fitted_10_to135
