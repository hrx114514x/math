import Suite.FranklV22YZLateAllowance136LowY3240Floor884
import Suite.FranklV22YZLateAllowance136Upper20ToFittedQ
import Suite.FranklV22YZLateAllowance136LowY3234BandA884900
import Suite.FranklV22YZLateAllowance136LowY3436BandA884900
import Suite.FranklV22YZLateAllowance136LowY3638BandA884900
import Suite.FranklV22YZLateAllowance136LowY3840BandA884900
import Suite.FranklV22YZLateAllowance136LowY3234BandB884900
import Suite.FranklV22YZLateAllowance136LowY3436BandB884900
import Suite.FranklV22YZLateAllowance136LowY3638BandB884900
import Suite.FranklV22YZLateAllowance136LowY3840BandB884900

namespace FranklV22YZLateAllowance136Middle3240AllFitted
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

theorem actual_136_A_middle_32_to_40_all_fitted {q x y w : ℝ}
    (Q : Holds qBandA q) (X : x∈Icc (0.32:ℝ) 0.40)
    (Y : y∈Icc q (1:ℝ)) (W : w∈Icc (0:ℝ) 1)
    (FIT : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileA x y w := by
  have QQ := Q
  norm_num [Holds,qBandA,Rat.cast_ofScientific] at QQ
  by_cases LL : y≤(0.884:ℝ)
  · refine (by norm_num : (0:ℝ)<0.0001).trans (FranklV22YZLateAllowance136LowY3240Floor884.actual_profileA_lowY3240Floor884_paired_fast Q ?_ ?_ W FIT)
    · simpa only [Holds,FranklV22YZLateAllowance136LowY3240Floor884.lowerX,Rat.cast_ofScientific] using X
    · simpa only [Holds,FranklV22YZLateAllowance136LowY3240Floor884.lowerY,Rat.cast_ofScientific] using And.intro (by linarith only [QQ.1,Y.1] : (0.85:ℝ)≤y) LL
  by_cases HH : (0.90:ℝ)≤y
  · refine FranklV22YZLateAllowance136Upper20ToFittedQ.actual_136_A_upper_20_to_fitted_q Q (by linarith only [X.1]) (by linarith only [X.2,QQ.1,Y.1]) ?_ W FIT
    simpa only [Holds,FranklV22YZLateAllowance136WideUpperToOne.wholeUpperY,Rat.cast_ofScientific,Rat.cast_one] using And.intro HH Y.2
  have YY : (0.884:ℝ)≤y ∧ y≤(0.90:ℝ) := ⟨(lt_of_not_ge LL).le,(lt_of_not_ge HH).le⟩
  by_cases X0 : x≤(0.34:ℝ)
  · refine (by norm_num : (0:ℝ)<0.0001).trans (FranklV22YZLateAllowance136LowY3234BandA884900.actual_profileA_lowY3234BandA884900_paired_fast Q ?_ ?_ W FIT)
    · simpa only [Holds,FranklV22YZLateAllowance136LowY3234BandA884900.lowerX,Rat.cast_ofScientific] using And.intro X.1 X0
    · simpa only [Holds,FranklV22YZLateAllowance136LowY3234BandA884900.lowerY,Rat.cast_ofScientific] using YY
  by_cases X1 : x≤(0.36:ℝ)
  · refine (by norm_num : (0:ℝ)<0.0001).trans (FranklV22YZLateAllowance136LowY3436BandA884900.actual_profileA_lowY3436BandA884900_paired_fast Q ?_ ?_ W FIT)
    · simpa only [Holds,FranklV22YZLateAllowance136LowY3436BandA884900.lowerX,Rat.cast_ofScientific] using And.intro (lt_of_not_ge X0).le X1
    · simpa only [Holds,FranklV22YZLateAllowance136LowY3436BandA884900.lowerY,Rat.cast_ofScientific] using YY
  by_cases X2 : x≤(0.38:ℝ)
  · refine (by norm_num : (0:ℝ)<0.0001).trans (FranklV22YZLateAllowance136LowY3638BandA884900.actual_profileA_lowY3638BandA884900_paired_fast Q ?_ ?_ W FIT)
    · simpa only [Holds,FranklV22YZLateAllowance136LowY3638BandA884900.lowerX,Rat.cast_ofScientific] using And.intro (lt_of_not_ge X1).le X2
    · simpa only [Holds,FranklV22YZLateAllowance136LowY3638BandA884900.lowerY,Rat.cast_ofScientific] using YY
  · refine (by norm_num : (0:ℝ)<0.0001).trans (FranklV22YZLateAllowance136LowY3840BandA884900.actual_profileA_lowY3840BandA884900_paired_fast Q ?_ ?_ W FIT)
    · simpa only [Holds,FranklV22YZLateAllowance136LowY3840BandA884900.lowerX,Rat.cast_ofScientific] using And.intro (lt_of_not_ge X2).le X.2
    · simpa only [Holds,FranklV22YZLateAllowance136LowY3840BandA884900.lowerY,Rat.cast_ofScientific] using YY
#print axioms actual_136_A_middle_32_to_40_all_fitted

theorem actual_136_B_middle_32_to_40_all_fitted {q x y w : ℝ}
    (Q : Holds qBandB q) (X : x∈Icc (0.32:ℝ) 0.40)
    (Y : y∈Icc q (1:ℝ)) (W : w∈Icc (0:ℝ) 1)
    (FIT : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileB x y w := by
  have QQ := Q
  norm_num [Holds,qBandB,Rat.cast_ofScientific] at QQ
  by_cases LL : y≤(0.884:ℝ)
  · refine (by norm_num : (0:ℝ)<0.0001).trans (FranklV22YZLateAllowance136LowY3240Floor884.actual_profileB_lowY3240Floor884_paired_fast Q ?_ ?_ W FIT)
    · simpa only [Holds,FranklV22YZLateAllowance136LowY3240Floor884.lowerX,Rat.cast_ofScientific] using X
    · simpa only [Holds,FranklV22YZLateAllowance136LowY3240Floor884.lowerY,Rat.cast_ofScientific] using And.intro (by linarith only [QQ.1,Y.1] : (0.856:ℝ)≤y) LL
  by_cases HH : (0.90:ℝ)≤y
  · refine FranklV22YZLateAllowance136Upper20ToFittedQ.actual_136_B_upper_20_to_fitted_q Q (by linarith only [X.1]) (by linarith only [X.2,QQ.1,Y.1]) ?_ W FIT
    simpa only [Holds,FranklV22YZLateAllowance136WideUpperToOne.wholeUpperY,Rat.cast_ofScientific,Rat.cast_one] using And.intro HH Y.2
  have YY : (0.884:ℝ)≤y ∧ y≤(0.90:ℝ) := ⟨(lt_of_not_ge LL).le,(lt_of_not_ge HH).le⟩
  by_cases X0 : x≤(0.34:ℝ)
  · refine (by norm_num : (0:ℝ)<0.0001).trans (FranklV22YZLateAllowance136LowY3234BandB884900.actual_profileB_lowY3234BandB884900_paired_fast Q ?_ ?_ W FIT)
    · simpa only [Holds,FranklV22YZLateAllowance136LowY3234BandB884900.lowerX,Rat.cast_ofScientific] using And.intro X.1 X0
    · simpa only [Holds,FranklV22YZLateAllowance136LowY3234BandB884900.lowerY,Rat.cast_ofScientific] using YY
  by_cases X1 : x≤(0.36:ℝ)
  · refine (by norm_num : (0:ℝ)<0.0001).trans (FranklV22YZLateAllowance136LowY3436BandB884900.actual_profileB_lowY3436BandB884900_paired_fast Q ?_ ?_ W FIT)
    · simpa only [Holds,FranklV22YZLateAllowance136LowY3436BandB884900.lowerX,Rat.cast_ofScientific] using And.intro (lt_of_not_ge X0).le X1
    · simpa only [Holds,FranklV22YZLateAllowance136LowY3436BandB884900.lowerY,Rat.cast_ofScientific] using YY
  by_cases X2 : x≤(0.38:ℝ)
  · refine (by norm_num : (0:ℝ)<0.0001).trans (FranklV22YZLateAllowance136LowY3638BandB884900.actual_profileB_lowY3638BandB884900_paired_fast Q ?_ ?_ W FIT)
    · simpa only [Holds,FranklV22YZLateAllowance136LowY3638BandB884900.lowerX,Rat.cast_ofScientific] using And.intro (lt_of_not_ge X1).le X2
    · simpa only [Holds,FranklV22YZLateAllowance136LowY3638BandB884900.lowerY,Rat.cast_ofScientific] using YY
  · refine (by norm_num : (0:ℝ)<0.0001).trans (FranklV22YZLateAllowance136LowY3840BandB884900.actual_profileB_lowY3840BandB884900_paired_fast Q ?_ ?_ W FIT)
    · simpa only [Holds,FranklV22YZLateAllowance136LowY3840BandB884900.lowerX,Rat.cast_ofScientific] using And.intro (lt_of_not_ge X2).le X.2
    · simpa only [Holds,FranklV22YZLateAllowance136LowY3840BandB884900.lowerY,Rat.cast_ofScientific] using YY
#print axioms actual_136_B_middle_32_to_40_all_fitted

end FranklV22YZLateAllowance136Middle3240AllFitted
