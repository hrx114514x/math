import Suite.FranklV22YZLateS30SmallB080100Upper
import Suite.FranklV22YZLateS30BAllFitted10to135
import Suite.FranklV22YZLateAllowance136AllTinyAllY

namespace FranklV22YZLateS30BAllFittedTo135
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandB)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZLateActualFittedEndpointDispatch (actual_fitted_rate_between)
open FranklV22YZEarlyTangent (A0)

theorem actual_136_B_all_fitted_to135 {x y q w : ℝ}
    (Q : Holds qBandB q) (LX : 0<x) (X : x≤(0.135:ℝ))
    (XY : x≤y) (Y1 : y≤1) (W : w∈Icc (0:ℝ) 1)
    (FIT : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileB x y w := by
  by_cases T : (0.10:ℝ)≤x
  · exact FranklV22YZLateS30BAllFitted10to135.actual_136_B_all_fitted_10_to135
      Q ⟨T,X⟩ XY Y1 W FIT
  have X0 : x∈Ioc (0:ℝ) 1 := ⟨LX,XY.trans Y1⟩
  have Y0 : y∈Ioc (0:ℝ) 1 := ⟨LX.trans_le XY,Y1⟩
  have QB : q∈Icc (0.856:ℝ) 0.8595 := by
    simpa only [Holds,qBandB,Rat.cast_ofScientific] using Q
  have Q0 : q∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.856).trans_le QB.1,
    QB.2.trans (by norm_num)⟩
  have QY := (actual_fitted_rate_between X0 Y0 Q0 XY W FIT).2
  by_cases U : x≤(0.08:ℝ)
  · exact (by norm_num : (0:ℝ)<0.0001).trans
      (FranklV22YZLateAllowance136AllTinyAllY.actual_B_all_x_to_08_all_y Q LX U QY Y1 W FIT)
  by_cases H : y≤(0.94:ℝ)
  · exact FranklV22YZLateAllowance136AllSmallThrough94.actual_B_all_x_to_20_q_through94 Q LX
      (X.trans (by norm_num)) QY H W FIT
  · exact FranklV22YZLateS30SmallB080100Upper.actual_small_B_upper Q
      ⟨(lt_of_not_ge U).le,(lt_of_not_ge T).le⟩ ⟨(lt_of_not_ge H).le,Y1⟩ W FIT
end FranklV22YZLateS30BAllFittedTo135
#print axioms FranklV22YZLateS30BAllFittedTo135.actual_136_B_all_fitted_to135
