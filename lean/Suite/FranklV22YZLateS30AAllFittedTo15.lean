import Suite.FranklV22YZLateAllowance136Middle135To15AFullUpper
import Suite.FranklV22YZLateS30AAllFittedTo135
import Suite.FranklV22YZLateAllowance136AllSmallThrough94
namespace FranklV22YZLateS30AAllFittedTo15
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA)
open FranklV22YZLateActualFittedEndpointDispatch (actual_fitted_rate_between)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)
theorem actual_136_A_all_fitted_to15 {x y q w : ℝ}
    (Q : Holds qBandA q) (LX : 0<x) (HX : x≤(0.15:ℝ)) (XY : x≤y)
    (Y1 : y≤1) (W : w∈Icc (0:ℝ) 1) (FIT : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileA x y w := by
  by_cases U : x≤(0.135:ℝ)
  · exact FranklV22YZLateS30AAllFittedTo135.actual_136_A_all_fitted_to135 Q LX U XY Y1 W FIT
  by_cases T : (0.94:ℝ)≤y
  · exact FranklV22YZLateAllowance136Middle135To15AFullUpper.actual_136_A_high_135_to15 Q ⟨(lt_of_not_ge U).le,HX⟩ ⟨T,Y1⟩ W FIT
  · have X0 : x∈Ioc (0:ℝ) 1 := ⟨LX,XY.trans Y1⟩
    have Y0 : y∈Ioc (0:ℝ) 1 := ⟨LX.trans_le XY,Y1⟩
    have QB : q∈Icc (0.85:ℝ) 0.85225 := by simpa only [Holds,qBandA,Rat.cast_ofScientific] using Q
    have Q0 : q∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.85).trans_le QB.1,QB.2.trans (by norm_num)⟩
    have QY := (actual_fitted_rate_between X0 Y0 Q0 XY W FIT).2
    exact FranklV22YZLateAllowance136AllSmallThrough94.actual_A_all_x_to_20_q_through94 Q LX
      (HX.trans (by norm_num)) QY (lt_of_not_ge T).le W FIT
end FranklV22YZLateS30AAllFittedTo15
#print axioms FranklV22YZLateS30AAllFittedTo15.actual_136_A_all_fitted_to15
