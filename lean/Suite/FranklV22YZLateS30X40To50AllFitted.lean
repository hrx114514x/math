import Suite.FranklV22YZLateAllowance136Mid45AllFittedRates
import Suite.FranklV22YZLateAllowance136Mid45To475AllFittedRates
import Suite.FranklV22YZLateS30LowX475To49AllFitted
import Suite.FranklV22YZLateS30LowX49To50AllFitted

namespace FranklV22YZLateS30X40To50AllFitted
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

theorem actual_136_A_x40to50_all_fitted {q x y w : ℝ}
    (Q : Holds qBandA q) (X : x∈Icc (0.40:ℝ) 0.50) (XY : x≤y) (Y1 : y≤1)
    (W : w∈Icc (0:ℝ) 1) (F : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileA x y w := by
  have Y0 : y∈Ioc (0:ℝ) 1 := ⟨((by norm_num : (0:ℝ)<0.40).trans_le X.1).trans_le XY,Y1⟩
  by_cases L : x≤(0.45:ℝ)
  · refine FranklV22YZLateAllowance136Mid45AllFittedRates.actual_136_A_mid45_all_fitted Q ?_ Y0 XY W F
    simpa only [Holds,FranklV22YZLateAllowance136Mid45LowerTo88PaidEnds.lowerX,Rat.cast_ofScientific] using And.intro X.1 L
  by_cases M : x≤(0.475:ℝ)
  · refine FranklV22YZLateAllowance136Mid45To475AllFittedRates.actual_136_A_mid45to475_all_fitted Q ?_ Y0 XY W F
    simpa only [Holds,FranklV22YZLateAllowance136LowX45To475Y85To873A.xBand,Rat.cast_ofScientific] using And.intro (lt_of_not_ge L).le M
  by_cases U : x≤(0.49:ℝ)
  · exact FranklV22YZLateS30LowX475To49AllFitted.actual_136_A_x475to49_all_fitted Q ⟨(lt_of_not_ge M).le,U⟩ XY Y1 W F
  · exact FranklV22YZLateS30LowX49To50AllFitted.actual_136_A_x49to50_all_fitted Q
      ⟨(lt_of_not_ge U).le,X.2⟩ XY Y1 W F
#print axioms actual_136_A_x40to50_all_fitted

theorem actual_136_B_x40to50_all_fitted {q x y w : ℝ}
    (Q : Holds qBandB q) (X : x∈Icc (0.40:ℝ) 0.50) (XY : x≤y) (Y1 : y≤1)
    (W : w∈Icc (0:ℝ) 1) (F : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileB x y w := by
  have Y0 : y∈Ioc (0:ℝ) 1 := ⟨((by norm_num : (0:ℝ)<0.40).trans_le X.1).trans_le XY,Y1⟩
  by_cases L : x≤(0.45:ℝ)
  · refine FranklV22YZLateAllowance136Mid45AllFittedRates.actual_136_B_mid45_all_fitted Q ?_ Y0 XY W F
    simpa only [Holds,FranklV22YZLateAllowance136Mid45LowerTo88PaidEnds.lowerX,Rat.cast_ofScientific] using And.intro X.1 L
  by_cases M : x≤(0.475:ℝ)
  · refine FranklV22YZLateAllowance136Mid45To475AllFittedRates.actual_136_B_mid45to475_all_fitted Q ?_ Y0 XY W F
    simpa only [Holds,FranklV22YZLateAllowance136LowX45To475Y85To873A.xBand,Rat.cast_ofScientific] using And.intro (lt_of_not_ge L).le M
  by_cases U : x≤(0.49:ℝ)
  · exact FranklV22YZLateS30LowX475To49AllFitted.actual_136_B_x475to49_all_fitted Q ⟨(lt_of_not_ge M).le,U⟩ XY Y1 W F
  · exact FranklV22YZLateS30LowX49To50AllFitted.actual_136_B_x49to50_all_fitted Q
      ⟨(lt_of_not_ge U).le,X.2⟩ XY Y1 W F
#print axioms actual_136_B_x40to50_all_fitted
end FranklV22YZLateS30X40To50AllFitted
