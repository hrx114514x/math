import Suite.FranklV22YZLateAllowance136AllSmallThrough94
import Suite.FranklV22YZLateAllowance136LowX15To17High94To999TwoFaces
import Suite.FranklV22YZLateAllowance136EntireHighCollar

namespace FranklV22YZLateAllowance136LowX15To17High94ToOne
open Real Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateAllowance136HighEdgeNumerics (smallRateCore highEdge)
open FranklV22YZLateAllowance136EntireHighCollar
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

theorem actual_136_B_x15to17_y94_to_one {q x y w : ℝ}
    (Q : Holds qBandB q) (X : x∈Icc (0.15:ℝ) 0.17)
    (Y : y∈Icc (0.94:ℝ) 1)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0:ℝ)<genuinePaidPair profileB x y w := by
  by_cases HY : y≤(0.999:ℝ)
  · have XX : Holds FranklV22YZLateAllowance136LowX15To17High94To999TwoFaces.xBand x := by
      simpa only [Holds,FranklV22YZLateAllowance136LowX15To17High94To999TwoFaces.xBand,Rat.cast_ofScientific] using X
    have YY : Holds FranklV22YZLateAllowance136LowX15To17High94To999TwoFaces.yBand y := by
      simpa only [Holds,FranklV22YZLateAllowance136LowX15To17High94To999TwoFaces.yBand,Rat.cast_ofScientific] using
        (show y∈Icc (0.94:ℝ) 0.999 from ⟨Y.1,HY⟩)
    exact FranklV22YZLateAllowance136LowX15To17High94To999TwoFaces.actual_136_B_low15to17_high_tail Q XX YY W Fit
  · have XX : Holds smallRateCore x := by
      simpa only [Holds,smallRateCore,Rat.cast_ofScientific] using
        (show x∈Icc (0.135:ℝ) 0.20 from ⟨(by norm_num : (0.135:ℝ)≤0.15).trans X.1,X.2.trans (by norm_num)⟩)
    have YY : Holds highEdge y := by
      simpa only [Holds,highEdge,Rat.cast_ofScientific,Rat.cast_one] using
        (show y∈Icc (0.999:ℝ) 1 from ⟨(lt_of_not_ge HY).le,Y.2⟩)
    exact (by norm_num : (0:ℝ)<0.0001).trans (actual_profileB_entire_high_rate_collar Q XX YY Fit)

#print axioms actual_136_B_x15to17_y94_to_one

theorem actual_136_B_x15to17_all_y {q x y w : ℝ}
    (Q : Holds qBandB q) (X : x∈Icc (0.15:ℝ) 0.17)
    (L : q≤y) (U : y≤1) (W : w∈Icc (0:ℝ) 1)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0:ℝ)<genuinePaidPair profileB x y w := by
  by_cases H : y≤(0.94:ℝ)
  · exact FranklV22YZLateAllowance136AllSmallThrough94.actual_B_all_x_to_20_q_through94 Q
      ((by norm_num : (0:ℝ)<0.15).trans_le X.1) (X.2.trans (by norm_num)) L H W Fit
  · exact actual_136_B_x15to17_y94_to_one Q X ⟨(lt_of_not_ge H).le,U⟩ W Fit

#print axioms actual_136_B_x15to17_all_y

end FranklV22YZLateAllowance136LowX15To17High94ToOne

