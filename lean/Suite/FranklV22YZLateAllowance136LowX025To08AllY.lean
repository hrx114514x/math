import Suite.FranklV22YZLateAllowance136AllSmallThrough90
import Suite.FranklV22YZLateAllowance136LowX025To08Middle90To94
import Suite.FranklV22YZLateAllowance136LowX025To08High94ToOne

namespace FranklV22YZLateAllowance136LowX025To08AllY
open Real Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

theorem actual_A_all_y {q x y w : ℝ}
    (Q : Holds qBandA q) (X : x∈Icc (0.025:ℝ) 0.08)
    (L : q≤y) (U : y≤1) (W : w∈Icc (0:ℝ) 1)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0001:ℝ)<genuinePaidPair profileA x y w := by
  by_cases hL : y≤(0.90:ℝ)
  · have x0 : 0<x := lt_of_lt_of_le (by norm_num : (0:ℝ)<0.025) X.1
    have xu : x≤(0.20:ℝ) := le_trans X.2 (by norm_num)
    exact (by norm_num : (0.0001:ℝ)<0.0005).trans
      (FranklV22YZLateAllowance136AllSmallThrough90.actual_A_all_x_to_20_q_through90 Q x0 xu L hL W Fit)
  by_cases hM : y≤(0.94:ℝ)
  · have XX : Holds FranklV22YZLateAllowance136LowX025To08Middle90To94.xBand x := by
      simpa only [Holds,FranklV22YZLateAllowance136LowX025To08Middle90To94.xBand,Rat.cast_ofScientific] using X
    have YY : Holds FranklV22YZLateAllowance136LowX025To08Middle90To94.yBand y := by
      simpa only [Holds,FranklV22YZLateAllowance136LowX025To08Middle90To94.yBand,Rat.cast_ofScientific] using
        (show y∈Icc (0.90:ℝ) 0.94 from ⟨(lt_of_not_ge hL).le,hM⟩)
    exact FranklV22YZLateAllowance136LowX025To08Middle90To94.actual_136_A_low025to08_middle_tail Q XX YY W Fit
  · have XX : Holds FranklV22YZLateAllowance136LowX025To08High94ToOne.xBand x := by
      simpa only [Holds,FranklV22YZLateAllowance136LowX025To08High94ToOne.xBand,Rat.cast_ofScientific] using X
    have YY : Holds FranklV22YZLateAllowance136LowX025To08High94ToOne.yBand y := by
      simpa only [Holds,FranklV22YZLateAllowance136LowX025To08High94ToOne.yBand,Rat.cast_ofScientific,Rat.cast_one] using
        (show y∈Icc (0.94:ℝ) 1 from ⟨(lt_of_not_ge hM).le,U⟩)
    exact FranklV22YZLateAllowance136LowX025To08High94ToOne.actual_136_A_low025to08_high_tail Q XX YY W Fit

#print axioms actual_A_all_y

theorem actual_B_all_y {q x y w : ℝ}
    (Q : Holds qBandB q) (X : x∈Icc (0.025:ℝ) 0.08)
    (L : q≤y) (U : y≤1) (W : w∈Icc (0:ℝ) 1)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0001:ℝ)<genuinePaidPair profileB x y w := by
  by_cases hL : y≤(0.90:ℝ)
  · have x0 : 0<x := lt_of_lt_of_le (by norm_num : (0:ℝ)<0.025) X.1
    have xu : x≤(0.20:ℝ) := le_trans X.2 (by norm_num)
    exact (by norm_num : (0.0001:ℝ)<0.0005).trans
      (FranklV22YZLateAllowance136AllSmallThrough90.actual_B_all_x_to_20_q_through90 Q x0 xu L hL W Fit)
  by_cases hM : y≤(0.94:ℝ)
  · have XX : Holds FranklV22YZLateAllowance136LowX025To08Middle90To94.xBand x := by
      simpa only [Holds,FranklV22YZLateAllowance136LowX025To08Middle90To94.xBand,Rat.cast_ofScientific] using X
    have YY : Holds FranklV22YZLateAllowance136LowX025To08Middle90To94.yBand y := by
      simpa only [Holds,FranklV22YZLateAllowance136LowX025To08Middle90To94.yBand,Rat.cast_ofScientific] using
        (show y∈Icc (0.90:ℝ) 0.94 from ⟨(lt_of_not_ge hL).le,hM⟩)
    exact FranklV22YZLateAllowance136LowX025To08Middle90To94.actual_136_B_low025to08_middle_tail Q XX YY W Fit
  · have XX : Holds FranklV22YZLateAllowance136LowX025To08High94ToOne.xBand x := by
      simpa only [Holds,FranklV22YZLateAllowance136LowX025To08High94ToOne.xBand,Rat.cast_ofScientific] using X
    have YY : Holds FranklV22YZLateAllowance136LowX025To08High94ToOne.yBand y := by
      simpa only [Holds,FranklV22YZLateAllowance136LowX025To08High94ToOne.yBand,Rat.cast_ofScientific,Rat.cast_one] using
        (show y∈Icc (0.94:ℝ) 1 from ⟨(lt_of_not_ge hM).le,U⟩)
    exact FranklV22YZLateAllowance136LowX025To08High94ToOne.actual_136_B_low025to08_high_tail Q XX YY W Fit

#print axioms actual_B_all_y

end FranklV22YZLateAllowance136LowX025To08AllY

