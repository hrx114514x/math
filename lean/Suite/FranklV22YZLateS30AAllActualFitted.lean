import Suite.FranklV22YZLateS30AAllFittedTo15
import Suite.FranklV22YZLateS30BothAllFittedFrom17
import Suite.FranklV22YZLateAllowance136AllSmallThrough94
import Suite.FranklV22YZLateAllowance136Middle15To17AUpper999Y94To955
import Suite.FranklV22YZLateAllowance136Middle15To17AUpper999Y955To97
import Suite.FranklV22YZLateAllowance136Middle15To17AUpper999Y97To985
import Suite.FranklV22YZLateAllowance136LowX15To17High985To999Seam
import Suite.FranklV22YZLateAllowance136EntireHighCollar

namespace FranklV22YZLateS30AAllActualFitted
open Real Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZLateActualFittedEndpointDispatch (actual_fitted_rate_between)
open FranklV22YZLateAllowance136HighEdgeNumerics (smallRateCore highEdge)
open FranklV22YZEarlyTangent (A0)

theorem actual_136_A_all_sorted_fitted {x y q w : ℝ}
    (Q : Holds qBandA q) (LX : 0<x) (XY : x≤y) (Y1 : y≤1)
    (W : w∈Icc (0:ℝ) 1) (FIT : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileA x y w := by
  by_cases High : (0.17:ℝ)≤x
  · exact FranklV22YZLateS30BothAllFittedFrom17.actual_136_A_all_fitted_from17 Q High XY Y1 W FIT
  by_cases Low : x≤(0.15:ℝ)
  · exact FranklV22YZLateS30AAllFittedTo15.actual_136_A_all_fitted_to15 Q LX Low XY Y1 W FIT
  have Xb : x∈Icc (0.15:ℝ) 0.17 := ⟨(lt_of_not_ge Low).le,(lt_of_not_ge High).le⟩
  by_cases H0 : y≤(0.94:ℝ)
  · have X0 : x∈Ioc (0:ℝ) 1 := ⟨LX,XY.trans Y1⟩
    have Y0 : y∈Ioc (0:ℝ) 1 := ⟨LX.trans_le XY,Y1⟩
    have QB : q∈Icc (0.85:ℝ) 0.85225 := by simpa only [Holds,qBandA,Rat.cast_ofScientific] using Q
    have Q0 : q∈Ioc (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.85).trans_le QB.1,QB.2.trans (by norm_num)⟩
    have QY := (actual_fitted_rate_between X0 Y0 Q0 XY W FIT).2
    exact FranklV22YZLateAllowance136AllSmallThrough94.actual_A_all_x_to_20_q_through94 Q LX
      (Xb.2.trans (by norm_num)) QY H0 W FIT
  by_cases H1 : y≤(0.955:ℝ)
  · have XX : Holds FranklV22YZLateAllowance136Middle15To17AUpper999Y94To955.upperX x := by
      simpa only [Holds,FranklV22YZLateAllowance136Middle15To17AUpper999Y94To955.upperX,Rat.cast_ofScientific] using Xb
    have YY : Holds FranklV22YZLateAllowance136Middle15To17AUpper999Y94To955.upperY y := by
      simpa only [Holds,FranklV22YZLateAllowance136Middle15To17AUpper999Y94To955.upperY,Rat.cast_ofScientific] using
        (show y∈Icc (0.94:ℝ) 0.955 from ⟨(lt_of_not_ge H0).le,H1⟩)
    exact FranklV22YZLateAllowance136Middle15To17AUpper999Y94To955.original_136_A_middle15to17_upper999_y94to955 Q XX YY W FIT
  by_cases H2 : y≤(0.97:ℝ)
  · have XX : Holds FranklV22YZLateAllowance136Middle15To17AUpper999Y955To97.upperX x := by
      simpa only [Holds,FranklV22YZLateAllowance136Middle15To17AUpper999Y955To97.upperX,Rat.cast_ofScientific] using Xb
    have YY : Holds FranklV22YZLateAllowance136Middle15To17AUpper999Y955To97.upperY y := by
      simpa only [Holds,FranklV22YZLateAllowance136Middle15To17AUpper999Y955To97.upperY,Rat.cast_ofScientific] using
        (show y∈Icc (0.955:ℝ) 0.97 from ⟨(lt_of_not_ge H1).le,H2⟩)
    exact FranklV22YZLateAllowance136Middle15To17AUpper999Y955To97.original_136_A_middle15to17_upper999_y955to97 Q XX YY W FIT
  by_cases H3 : y≤(0.985:ℝ)
  · have XX : Holds FranklV22YZLateAllowance136Middle15To17AUpper999Y97To985.upperX x := by
      simpa only [Holds,FranklV22YZLateAllowance136Middle15To17AUpper999Y97To985.upperX,Rat.cast_ofScientific] using Xb
    have YY : Holds FranklV22YZLateAllowance136Middle15To17AUpper999Y97To985.upperY y := by
      simpa only [Holds,FranklV22YZLateAllowance136Middle15To17AUpper999Y97To985.upperY,Rat.cast_ofScientific] using
        (show y∈Icc (0.97:ℝ) 0.985 from ⟨(lt_of_not_ge H2).le,H3⟩)
    exact FranklV22YZLateAllowance136Middle15To17AUpper999Y97To985.original_136_A_middle15to17_upper999_y97to985 Q XX YY W FIT
  by_cases H4 : y≤(0.999:ℝ)
  · have XX : Holds FranklV22YZLateAllowance136LowX15To17High985To999Seam.xBand x := by
      simpa only [Holds,FranklV22YZLateAllowance136LowX15To17High985To999Seam.xBand,Rat.cast_ofScientific] using Xb
    have YY : Holds FranklV22YZLateAllowance136LowX15To17High985To999Seam.yBand y := by
      simpa only [Holds,FranklV22YZLateAllowance136LowX15To17High985To999Seam.yBand,Rat.cast_ofScientific] using
        (show y∈Icc (0.985:ℝ) 0.999 from ⟨(lt_of_not_ge H3).le,H4⟩)
    exact (by norm_num : (0:ℝ)<0.0001).trans
      (FranklV22YZLateAllowance136LowX15To17High985To999Seam.actual_136_A_low15to17_high_tail Q XX YY W FIT)
  · have XX : Holds smallRateCore x := by
      simpa only [Holds,smallRateCore,Rat.cast_ofScientific] using
        (show x∈Icc (0.135:ℝ) 0.20 from
          ⟨(by norm_num : (0.135:ℝ)≤0.15).trans Xb.1,Xb.2.trans (by norm_num)⟩)
    have YY : Holds highEdge y := by
      simpa only [Holds,highEdge,Rat.cast_ofScientific,Rat.cast_one] using
        (show y∈Icc (0.999:ℝ) 1 from ⟨(lt_of_not_ge H4).le,Y1⟩)
    exact (by norm_num : (0:ℝ)<0.00005).trans
      (FranklV22YZLateAllowance136EntireHighCollar.actual_profileA_entire_high_rate_collar Q XX YY FIT)

end FranklV22YZLateS30AAllActualFitted
#print axioms FranklV22YZLateS30AAllActualFitted.actual_136_A_all_sorted_fitted

