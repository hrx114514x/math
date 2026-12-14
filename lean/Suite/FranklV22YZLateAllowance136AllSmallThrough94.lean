import Suite.FranklV22YZLateAllowance136AllSmallThrough90
import Suite.FranklV22YZLateAllowance136LowX0125To025Middle90To94
import Suite.FranklV22YZLateAllowance136LowX025To08Middle90To94
import Suite.FranklV22YZLateAllowance136Central08ToQ
import Suite.FranklV22YZLateAllowance136AllTail80

namespace FranklV22YZLateAllowance136AllSmallThrough94
open Real Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

theorem actual_A_all_x_to_20_q_through94 {q x y w : ℝ}
    (Q : Holds qBandA q) (Lx : 0<x) (Ux : x≤(0.20:ℝ))
    (L : q≤y) (U : y≤(0.94:ℝ)) (W : w∈Icc (0:ℝ) 1)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0:ℝ)<genuinePaidPair profileA x y w := by
  by_cases hL : y≤(0.90:ℝ)
  · exact (by norm_num : (0:ℝ)<0.0005).trans
      (FranklV22YZLateAllowance136AllSmallThrough90.actual_A_all_x_to_20_q_through90 Q Lx Ux L hL W Fit)
  have Y : y∈Icc (0.90:ℝ) 0.94 := ⟨(lt_of_not_ge hL).le,U⟩
  by_cases hx : x≤(0.0125:ℝ)
  · have xd : x≤FranklV22YZLateAllowance136SharperSmallRate80.cutoff := by
      unfold FranklV22YZLateAllowance136SharperSmallRate80.cutoff
      convert hx using 1 <;> norm_num
    exact (by norm_num : (0:ℝ)<0.001).trans
      (FranklV22YZLateAllowance136AllTail80.actual_profileA_all_small_rate_to_80 Q Lx xd
        (U.trans (by norm_num)) L W Fit)
  by_cases ha : x≤(0.025:ℝ)
  · have XX : Holds FranklV22YZLateAllowance136LowX0125To025Middle90To94.xBand x := by
      simpa only [Holds,FranklV22YZLateAllowance136LowX0125To025Middle90To94.xBand,Rat.cast_ofScientific] using
        (show x∈Icc (0.0125:ℝ) 0.025 from ⟨(lt_of_not_ge hx).le,ha⟩)
    have YY : Holds FranklV22YZLateAllowance136LowX0125To025Middle90To94.yBand y := by
      simpa only [Holds,FranklV22YZLateAllowance136LowX0125To025Middle90To94.yBand,Rat.cast_ofScientific] using Y
    exact (by norm_num : (0:ℝ)<0.0001).trans (FranklV22YZLateAllowance136LowX0125To025Middle90To94.actual_136_A_low0125to025_middle_tail Q XX YY W Fit)
  by_cases hb : x≤(0.08:ℝ)
  · have XX : Holds FranklV22YZLateAllowance136LowX025To08Middle90To94.xBand x := by
      simpa only [Holds,FranklV22YZLateAllowance136LowX025To08Middle90To94.xBand,Rat.cast_ofScientific] using
        (show x∈Icc (0.025:ℝ) 0.08 from ⟨(lt_of_not_ge ha).le,hb⟩)
    have YY : Holds FranklV22YZLateAllowance136LowX025To08Middle90To94.yBand y := by
      simpa only [Holds,FranklV22YZLateAllowance136LowX025To08Middle90To94.yBand,Rat.cast_ofScientific] using Y
    exact (by norm_num : (0:ℝ)<0.0001).trans (FranklV22YZLateAllowance136LowX025To08Middle90To94.actual_136_A_low025to08_middle_tail Q XX YY W Fit)
  have XY : x≤y := by linarith only [Ux,Y.1]
  exact FranklV22YZLateAllowance136Central08ToQ.actual_136_A_central_08_to_fitted_q Q
    (lt_of_not_ge hb).le XY Y W Fit

#print axioms actual_A_all_x_to_20_q_through94

theorem actual_B_all_x_to_20_q_through94 {q x y w : ℝ}
    (Q : Holds qBandB q) (Lx : 0<x) (Ux : x≤(0.20:ℝ))
    (L : q≤y) (U : y≤(0.94:ℝ)) (W : w∈Icc (0:ℝ) 1)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0:ℝ)<genuinePaidPair profileB x y w := by
  by_cases hL : y≤(0.90:ℝ)
  · exact (by norm_num : (0:ℝ)<0.0005).trans
      (FranklV22YZLateAllowance136AllSmallThrough90.actual_B_all_x_to_20_q_through90 Q Lx Ux L hL W Fit)
  have Y : y∈Icc (0.90:ℝ) 0.94 := ⟨(lt_of_not_ge hL).le,U⟩
  by_cases hx : x≤(0.0125:ℝ)
  · have xd : x≤FranklV22YZLateAllowance136SharperSmallRate80.cutoff := by
      unfold FranklV22YZLateAllowance136SharperSmallRate80.cutoff
      convert hx using 1 <;> norm_num
    exact (by norm_num : (0:ℝ)<0.001).trans
      (FranklV22YZLateAllowance136AllTail80.actual_profileB_all_small_rate_to_80 Q Lx xd
        (U.trans (by norm_num)) L W Fit)
  by_cases ha : x≤(0.025:ℝ)
  · have XX : Holds FranklV22YZLateAllowance136LowX0125To025Middle90To94.xBand x := by
      simpa only [Holds,FranklV22YZLateAllowance136LowX0125To025Middle90To94.xBand,Rat.cast_ofScientific] using
        (show x∈Icc (0.0125:ℝ) 0.025 from ⟨(lt_of_not_ge hx).le,ha⟩)
    have YY : Holds FranklV22YZLateAllowance136LowX0125To025Middle90To94.yBand y := by
      simpa only [Holds,FranklV22YZLateAllowance136LowX0125To025Middle90To94.yBand,Rat.cast_ofScientific] using Y
    exact (by norm_num : (0:ℝ)<0.0001).trans (FranklV22YZLateAllowance136LowX0125To025Middle90To94.actual_136_B_low0125to025_middle_tail Q XX YY W Fit)
  by_cases hb : x≤(0.08:ℝ)
  · have XX : Holds FranklV22YZLateAllowance136LowX025To08Middle90To94.xBand x := by
      simpa only [Holds,FranklV22YZLateAllowance136LowX025To08Middle90To94.xBand,Rat.cast_ofScientific] using
        (show x∈Icc (0.025:ℝ) 0.08 from ⟨(lt_of_not_ge ha).le,hb⟩)
    have YY : Holds FranklV22YZLateAllowance136LowX025To08Middle90To94.yBand y := by
      simpa only [Holds,FranklV22YZLateAllowance136LowX025To08Middle90To94.yBand,Rat.cast_ofScientific] using Y
    exact (by norm_num : (0:ℝ)<0.0001).trans (FranklV22YZLateAllowance136LowX025To08Middle90To94.actual_136_B_low025to08_middle_tail Q XX YY W Fit)
  have XY : x≤y := by linarith only [Ux,Y.1]
  exact FranklV22YZLateAllowance136Central08ToQ.actual_136_B_central_08_to_fitted_q Q
    (lt_of_not_ge hb).le XY Y W Fit

#print axioms actual_B_all_x_to_20_q_through94

end FranklV22YZLateAllowance136AllSmallThrough94

