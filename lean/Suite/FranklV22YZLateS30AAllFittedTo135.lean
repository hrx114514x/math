import Suite.FranklV22YZLateAllowance136AllTinyAllY
import Suite.FranklV22YZLateAllowance136AllSmallThrough94
import Suite.FranklV22YZLateS30SmallUpperAClosed
namespace FranklV22YZLateS30AAllFittedTo135
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZLateActualFittedEndpointDispatch (actual_fitted_rate_between)
open FranklV22YZEarlyTangent (A0)
theorem actual_136_A_all_fitted_to135 {x y q w : ℝ}
    (Q : Holds qBandA q) (LX : 0<x) (HX : x≤(0.135:ℝ))
    (XY : x≤y) (Y1 : y≤1) (W : w∈Icc (0:ℝ) 1)
    (FIT : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileA x y w := by
  have X0 : x∈Ioc (0:ℝ) 1 := ⟨LX,XY.trans Y1⟩
  have Y0 : y∈Ioc (0:ℝ) 1 := ⟨LX.trans_le XY,Y1⟩
  have QB : q∈Icc (0.85:ℝ) 0.85225 := by
    simpa only [Holds,qBandA,Rat.cast_ofScientific] using Q
  have Q0 : q∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.85).trans_le QB.1,QB.2.trans (by norm_num)⟩
  have QY := (actual_fitted_rate_between X0 Y0 Q0 XY W FIT).2
  by_cases M : x≤(0.08:ℝ)
  · exact (by norm_num : (0:ℝ)<0.0001).trans
      (FranklV22YZLateAllowance136AllTinyAllY.actual_A_all_x_to_08_all_y Q LX M QY Y1 W FIT)
  by_cases T : y≤(0.94:ℝ)
  · exact FranklV22YZLateAllowance136AllSmallThrough94.actual_A_all_x_to_20_q_through94 Q LX
      (HX.trans (by norm_num)) QY T W FIT
  · exact FranklV22YZLateS30SmallUpperAClosed.actual_small_upper_A_closed
      ⟨(lt_of_not_ge M).le,HX⟩ ⟨(lt_of_not_ge T).le,Y1⟩ Q W FIT

end FranklV22YZLateS30AAllFittedTo135
#print axioms FranklV22YZLateS30AAllFittedTo135.actual_136_A_all_fitted_to135
