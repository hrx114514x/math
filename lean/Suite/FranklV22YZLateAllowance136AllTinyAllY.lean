import Suite.FranklV22YZLateAllowance136AllTail80
import Suite.FranklV22YZLateAllowance136AllSmallThrough90
import Suite.FranklV22YZLateAllowance136LowX0125To025Middle90To94
import Suite.FranklV22YZLateAllowance136LowX0125To025High94ToOne
import Suite.FranklV22YZLateAllowance136LowX025To08AllY

namespace FranklV22YZLateAllowance136AllTinyAllY
open Real Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

theorem actual_A_all_x_to_08_all_y {q x y w : ℝ}
    (Q : Holds qBandA q) (Lx : 0<x) (Ux : x≤(0.08:ℝ))
    (L : q≤y) (U : y≤1) (W : w∈Icc (0:ℝ) 1)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0001:ℝ)<genuinePaidPair profileA x y w := by
  by_cases h0 : x≤(0.0125:ℝ)
  · have xd : x≤FranklV22YZLateAllowance136SharperSmallRate80.cutoff := by
      unfold FranklV22YZLateAllowance136SharperSmallRate80.cutoff
      convert h0 using 1 <;> norm_num
    exact (by norm_num : (0.0001:ℝ)<0.001).trans
      (FranklV22YZLateAllowance136AllTail80.actual_profileA_all_small_rate_to_80 Q Lx xd U L W Fit)
  by_cases h1 : x≤(0.025:ℝ)
  · have X : x∈Icc (0.0125:ℝ) 0.025 := ⟨(lt_of_not_ge h0).le,h1⟩
    by_cases hL : y≤(0.90:ℝ)
    · exact (by norm_num : (0.0001:ℝ)<0.0005).trans
        (FranklV22YZLateAllowance136AllSmallThrough90.actual_A_all_x_to_20_q_through90 Q Lx
          (Ux.trans (by norm_num)) L hL W Fit)
    by_cases hM : y≤(0.94:ℝ)
    · have XX : Holds FranklV22YZLateAllowance136LowX0125To025Middle90To94.xBand x := by
        simpa only [Holds,FranklV22YZLateAllowance136LowX0125To025Middle90To94.xBand,Rat.cast_ofScientific] using X
      have YY : Holds FranklV22YZLateAllowance136LowX0125To025Middle90To94.yBand y := by
        simpa only [Holds,FranklV22YZLateAllowance136LowX0125To025Middle90To94.yBand,Rat.cast_ofScientific] using
          (show y∈Icc (0.90:ℝ) 0.94 from ⟨(lt_of_not_ge hL).le,hM⟩)
      exact FranklV22YZLateAllowance136LowX0125To025Middle90To94.actual_136_A_low0125to025_middle_tail Q XX YY W Fit
    · have XX : Holds FranklV22YZLateAllowance136LowX0125To025High94ToOne.xBand x := by
        simpa only [Holds,FranklV22YZLateAllowance136LowX0125To025High94ToOne.xBand,Rat.cast_ofScientific] using X
      have YY : Holds FranklV22YZLateAllowance136LowX0125To025High94ToOne.yBand y := by
        simpa only [Holds,FranklV22YZLateAllowance136LowX0125To025High94ToOne.yBand,Rat.cast_ofScientific,Rat.cast_one] using
          (show y∈Icc (0.94:ℝ) 1 from ⟨(lt_of_not_ge hM).le,U⟩)
      exact FranklV22YZLateAllowance136LowX0125To025High94ToOne.actual_136_A_low0125to025_high_tail Q XX YY W Fit
  · exact FranklV22YZLateAllowance136LowX025To08AllY.actual_A_all_y Q ⟨(lt_of_not_ge h1).le,Ux⟩ L U W Fit

#print axioms actual_A_all_x_to_08_all_y

theorem actual_B_all_x_to_08_all_y {q x y w : ℝ}
    (Q : Holds qBandB q) (Lx : 0<x) (Ux : x≤(0.08:ℝ))
    (L : q≤y) (U : y≤1) (W : w∈Icc (0:ℝ) 1)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0001:ℝ)<genuinePaidPair profileB x y w := by
  by_cases h0 : x≤(0.0125:ℝ)
  · have xd : x≤FranklV22YZLateAllowance136SharperSmallRate80.cutoff := by
      unfold FranklV22YZLateAllowance136SharperSmallRate80.cutoff
      convert h0 using 1 <;> norm_num
    exact (by norm_num : (0.0001:ℝ)<0.001).trans
      (FranklV22YZLateAllowance136AllTail80.actual_profileB_all_small_rate_to_80 Q Lx xd U L W Fit)
  by_cases h1 : x≤(0.025:ℝ)
  · have X : x∈Icc (0.0125:ℝ) 0.025 := ⟨(lt_of_not_ge h0).le,h1⟩
    by_cases hL : y≤(0.90:ℝ)
    · exact (by norm_num : (0.0001:ℝ)<0.0005).trans
        (FranklV22YZLateAllowance136AllSmallThrough90.actual_B_all_x_to_20_q_through90 Q Lx
          (Ux.trans (by norm_num)) L hL W Fit)
    by_cases hM : y≤(0.94:ℝ)
    · have XX : Holds FranklV22YZLateAllowance136LowX0125To025Middle90To94.xBand x := by
        simpa only [Holds,FranklV22YZLateAllowance136LowX0125To025Middle90To94.xBand,Rat.cast_ofScientific] using X
      have YY : Holds FranklV22YZLateAllowance136LowX0125To025Middle90To94.yBand y := by
        simpa only [Holds,FranklV22YZLateAllowance136LowX0125To025Middle90To94.yBand,Rat.cast_ofScientific] using
          (show y∈Icc (0.90:ℝ) 0.94 from ⟨(lt_of_not_ge hL).le,hM⟩)
      exact FranklV22YZLateAllowance136LowX0125To025Middle90To94.actual_136_B_low0125to025_middle_tail Q XX YY W Fit
    · have XX : Holds FranklV22YZLateAllowance136LowX0125To025High94ToOne.xBand x := by
        simpa only [Holds,FranklV22YZLateAllowance136LowX0125To025High94ToOne.xBand,Rat.cast_ofScientific] using X
      have YY : Holds FranklV22YZLateAllowance136LowX0125To025High94ToOne.yBand y := by
        simpa only [Holds,FranklV22YZLateAllowance136LowX0125To025High94ToOne.yBand,Rat.cast_ofScientific,Rat.cast_one] using
          (show y∈Icc (0.94:ℝ) 1 from ⟨(lt_of_not_ge hM).le,U⟩)
      exact FranklV22YZLateAllowance136LowX0125To025High94ToOne.actual_136_B_low0125to025_high_tail Q XX YY W Fit
  · exact FranklV22YZLateAllowance136LowX025To08AllY.actual_B_all_y Q ⟨(lt_of_not_ge h1).le,Ux⟩ L U W Fit

#print axioms actual_B_all_x_to_08_all_y

end FranklV22YZLateAllowance136AllTinyAllY

