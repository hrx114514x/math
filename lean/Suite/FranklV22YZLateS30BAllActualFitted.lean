import Suite.FranklV22YZLateAllowance136Middle135To15BFullUpper
import Suite.FranklV22YZLateAllowance136LowX15To17High94ToOne
import Suite.FranklV22YZLateS30BAllFittedTo135
import Suite.FranklV22YZLateS30BothAllFittedFrom17
namespace FranklV22YZLateS30BAllActualFitted
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandB)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZLateActualFittedEndpointDispatch (actual_fitted_rate_between)
open FranklV22YZEarlyTangent (A0)
theorem actual_136_B_all_sorted_fitted {x y q w : ℝ}
    (Q : Holds qBandB q) (LX : 0<x) (XY : x≤y) (Y1 : y≤1)
    (W : w∈Icc (0:ℝ) 1) (FIT : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileB x y w := by
  by_cases High : (0.17:ℝ)≤x
  · exact FranklV22YZLateS30BothAllFittedFrom17.actual_136_B_all_fitted_from17 Q High XY Y1 W FIT
  by_cases Low : x≤(0.135:ℝ)
  · exact FranklV22YZLateS30BAllFittedTo135.actual_136_B_all_fitted_to135 Q LX Low XY Y1 W FIT
  have X0 : x∈Ioc (0:ℝ) 1 := ⟨LX,XY.trans Y1⟩
  have Y0 : y∈Ioc (0:ℝ) 1 := ⟨LX.trans_le XY,Y1⟩
  have QB : q∈Icc (0.856:ℝ) 0.8595 := by simpa only [Holds,qBandB,Rat.cast_ofScientific] using Q
  have Q0 : q∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.856).trans_le QB.1,QB.2.trans (by norm_num)⟩
  have QY := (actual_fitted_rate_between X0 Y0 Q0 XY W FIT).2
  by_cases M : (0.15:ℝ)≤x
  · exact FranklV22YZLateAllowance136LowX15To17High94ToOne.actual_136_B_x15to17_all_y
      Q ⟨M,(lt_of_not_ge High).le⟩ QY Y1 W FIT
  by_cases T : (0.94:ℝ)≤y
  · exact FranklV22YZLateAllowance136Middle135To15BFullUpper.actual_136_B_high_135_to15 Q
      ⟨(lt_of_not_ge Low).le,(lt_of_not_ge M).le⟩ ⟨T,Y1⟩ W FIT
  · exact FranklV22YZLateAllowance136AllSmallThrough94.actual_B_all_x_to_20_q_through94 Q LX
      ((lt_of_not_ge M).le.trans (by norm_num)) QY (lt_of_not_ge T).le W FIT
end FranklV22YZLateS30BAllActualFitted
#print axioms FranklV22YZLateS30BAllActualFitted.actual_136_B_all_sorted_fitted
