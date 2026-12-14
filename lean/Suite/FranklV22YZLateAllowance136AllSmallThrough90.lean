import Suite.FranklV22YZLateAllowance136AllTail80
import Suite.FranklV22YZLateAllowance136LowX0125To025LowerTo90
import Suite.FranklV22YZLateAllowance136LowX025To05LowerTo90
import Suite.FranklV22YZLateAllowance136LowX05To08LowerTo90
import Suite.FranklV22YZLateAllowance136LowX08To20LowerThrough94

namespace FranklV22YZLateAllowance136AllSmallThrough90
open Real Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

theorem actual_A_all_x_to_20_q_through90 {q x y w : ℝ}
    (Q : Holds qBandA q) (Lx : 0<x) (Ux : x≤(0.20:ℝ))
    (L : q≤y) (U : y≤(0.90:ℝ)) (W : w∈Icc (0:ℝ) 1)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0005:ℝ)<genuinePaidPair profileA x y w := by
  by_cases h0 : x≤(0.0125:ℝ)
  · have xd : x≤FranklV22YZLateAllowance136SharperSmallRate80.cutoff := by
      unfold FranklV22YZLateAllowance136SharperSmallRate80.cutoff
      convert h0 using 1 <;> norm_num
    exact (by norm_num : (0.0005:ℝ)<0.001).trans
      (FranklV22YZLateAllowance136AllTail80.actual_profileA_all_small_rate_to_80 Q Lx xd
        (U.trans (by norm_num)) L W Fit)
  have Y : Holds (⟨0.85,0.90⟩:QInterval) y :=
    ⟨Q.1.trans L,by simpa only [Rat.cast_ofScientific] using U⟩
  by_cases h1 : x≤(0.025:ℝ)
  · have X : Holds FranklV22YZLateAllowance136LowX0125To025LowerTo88PaidEnds.lowerX x := by
      simpa only [Holds,FranklV22YZLateAllowance136LowX0125To025LowerTo88PaidEnds.lowerX,Rat.cast_ofScientific] using
        (show x∈Icc (0.0125:ℝ) 0.025 from ⟨(lt_of_not_ge h0).le,h1⟩)
    exact FranklV22YZLateAllowance136LowX0125To025LowerTo90.actual_136_A_low0125to025_lower_through90 Q X Y W Fit
  by_cases h2 : x≤(0.05:ℝ)
  · have X : Holds FranklV22YZLateAllowance136LowX025To05LowerTo88PaidEnds.lowerX x := by
      simpa only [Holds,FranklV22YZLateAllowance136LowX025To05LowerTo88PaidEnds.lowerX,Rat.cast_ofScientific] using
        (show x∈Icc (0.025:ℝ) 0.05 from ⟨(lt_of_not_ge h1).le,h2⟩)
    exact FranklV22YZLateAllowance136LowX025To05LowerTo90.actual_136_A_low025to05_lower_through90 Q X Y W Fit
  by_cases h3 : x≤(0.08:ℝ)
  · have X : Holds FranklV22YZLateAllowance136LowX05To08LowerTo88PaidEnds.lowerX x := by
      simpa only [Holds,FranklV22YZLateAllowance136LowX05To08LowerTo88PaidEnds.lowerX,Rat.cast_ofScientific] using
        (show x∈Icc (0.05:ℝ) 0.08 from ⟨(lt_of_not_ge h2).le,h3⟩)
    exact FranklV22YZLateAllowance136LowX05To08LowerTo90.actual_136_A_low05to08_lower_through90 Q X Y W Fit
  have X : Holds FranklV22YZLateAllowance136LowX08To20LowerThrough94.wholeX x := by
    simpa only [Holds,FranklV22YZLateAllowance136LowX08To20LowerThrough94.wholeX,Rat.cast_ofScientific] using
      (show x∈Icc (0.08:ℝ) 0.20 from ⟨(lt_of_not_ge h3).le,Ux⟩)
  exact FranklV22YZLateAllowance136LowX08To20LowerThrough94.actual_136_A_low_x08to20_q_through90 Q X L U W Fit

#print axioms actual_A_all_x_to_20_q_through90

theorem actual_B_all_x_to_20_q_through90 {q x y w : ℝ}
    (Q : Holds qBandB q) (Lx : 0<x) (Ux : x≤(0.20:ℝ))
    (L : q≤y) (U : y≤(0.90:ℝ)) (W : w∈Icc (0:ℝ) 1)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0005:ℝ)<genuinePaidPair profileB x y w := by
  by_cases h0 : x≤(0.0125:ℝ)
  · have xd : x≤FranklV22YZLateAllowance136SharperSmallRate80.cutoff := by
      unfold FranklV22YZLateAllowance136SharperSmallRate80.cutoff
      convert h0 using 1 <;> norm_num
    exact (by norm_num : (0.0005:ℝ)<0.001).trans
      (FranklV22YZLateAllowance136AllTail80.actual_profileB_all_small_rate_to_80 Q Lx xd
        (U.trans (by norm_num)) L W Fit)
  have Y : Holds (⟨0.856,0.90⟩:QInterval) y :=
    ⟨Q.1.trans L,by simpa only [Rat.cast_ofScientific] using U⟩
  by_cases h1 : x≤(0.025:ℝ)
  · have X : Holds FranklV22YZLateAllowance136LowX0125To025LowerTo88PaidEnds.lowerX x := by
      simpa only [Holds,FranklV22YZLateAllowance136LowX0125To025LowerTo88PaidEnds.lowerX,Rat.cast_ofScientific] using
        (show x∈Icc (0.0125:ℝ) 0.025 from ⟨(lt_of_not_ge h0).le,h1⟩)
    exact FranklV22YZLateAllowance136LowX0125To025LowerTo90.actual_136_B_low0125to025_lower_through90 Q X Y W Fit
  by_cases h2 : x≤(0.05:ℝ)
  · have X : Holds FranklV22YZLateAllowance136LowX025To05LowerTo88PaidEnds.lowerX x := by
      simpa only [Holds,FranklV22YZLateAllowance136LowX025To05LowerTo88PaidEnds.lowerX,Rat.cast_ofScientific] using
        (show x∈Icc (0.025:ℝ) 0.05 from ⟨(lt_of_not_ge h1).le,h2⟩)
    exact FranklV22YZLateAllowance136LowX025To05LowerTo90.actual_136_B_low025to05_lower_through90 Q X Y W Fit
  by_cases h3 : x≤(0.08:ℝ)
  · have X : Holds FranklV22YZLateAllowance136LowX05To08LowerTo88PaidEnds.lowerX x := by
      simpa only [Holds,FranklV22YZLateAllowance136LowX05To08LowerTo88PaidEnds.lowerX,Rat.cast_ofScientific] using
        (show x∈Icc (0.05:ℝ) 0.08 from ⟨(lt_of_not_ge h2).le,h3⟩)
    exact FranklV22YZLateAllowance136LowX05To08LowerTo90.actual_136_B_low05to08_lower_through90 Q X Y W Fit
  have X : Holds FranklV22YZLateAllowance136LowX08To20LowerThrough94.wholeX x := by
    simpa only [Holds,FranklV22YZLateAllowance136LowX08To20LowerThrough94.wholeX,Rat.cast_ofScientific] using
      (show x∈Icc (0.08:ℝ) 0.20 from ⟨(lt_of_not_ge h3).le,Ux⟩)
  exact FranklV22YZLateAllowance136LowX08To20LowerThrough94.actual_136_B_low_x08to20_q_through90 Q X L U W Fit

#print axioms actual_B_all_x_to_20_q_through90

end FranklV22YZLateAllowance136AllSmallThrough90

