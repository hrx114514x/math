import Suite.FranklV22YZLateActualFittedEndpointDispatch
import Suite.FranklV22YZLateFastHybridCompactCover
import Suite.FranklV22YZLateAllowance136LowMidLowerTo88PaidEnds
import Suite.FranklV22YZLateAllowance136LowMiddleFullUpperToOne
import Suite.FranklV22YZLateAllowance136LowMidLowerSeamA
import Suite.FranklV22YZLateAllowance136LowMidLowerSeamB

namespace FranklV22YZLateAllowance136LowMidAllFittedRates
open Real Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateAllowance136LowMidLowerTo88PaidEnds
  (lowerX lowerY actual_profileA_lower_paired_fast actual_profileB_lower_paired_fast)
open FranklV22YZLateAllowance136LowMiddleFullUpperToOne
  (allUpperY actual_136_A_low_mid_full_upper_to_one actual_136_B_low_mid_full_upper_to_one)
open FranklV22YZLateActualFittedEndpointDispatch (actual_fitted_rate_between)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateAllowance136LowMidLowerSeamA (yBand actual_136_A_low_mid_remaining_lower)
open FranklV22YZLateAllowance136LowMidLowerSeamB (actual_136_B_low_mid_remaining_lower)

private theorem lowerX_domain {x : ℝ} (X : Holds lowerX x) : x∈Ioc (0:ℝ) 1 := by
  norm_num [Holds,lowerX,Rat.cast_ofScientific] at X
  exact ⟨by linarith [X.1],by linarith [X.2]⟩

private theorem split_y {ql : ℚ} {y : ℝ} (L : (ql:ℝ)≤y) (R : y≤1) :
    Holds (lowerY ql) y ∨ Holds yBand y ∨ Holds allUpperY y := by
  by_cases h : y≤(0.88:ℝ)
  · left
    simpa only [Holds,lowerY,Rat.cast_ofScientific] using And.intro L h
  by_cases k : y≤(0.90:ℝ)
  · right; left
    simpa only [Holds,yBand,Rat.cast_ofScientific] using And.intro (lt_of_not_ge h).le k
  · right; right
    simpa only [Holds,allUpperY,Rat.cast_ofScientific,Rat.cast_one] using And.intro (lt_of_not_ge k).le R

theorem actual_136_A_low_mid_all_fitted {q x y w : ℝ}
    (Q : Holds qBandA q) (X : Holds lowerX x) (Y : y∈Ioc (0:ℝ) 1) (XY : x≤y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0005:ℝ)<genuinePaidPair profileA x y w := by
  have Q' := Q
  norm_num [Holds,qBandA,Rat.cast_ofScientific] at Q'
  have U : q∈Ioc (0:ℝ) 1 := ⟨by linarith [Q'.1],by linarith [Q'.2]⟩
  have qy := (actual_fitted_rate_between (lowerX_domain X) Y U XY W Fit).2
  have L : ((0.85:ℚ):ℝ)≤y := by norm_num [Rat.cast_ofScientific]; linarith [Q'.1,qy]
  rcases split_y L Y.2 with H|H|H
  · exact actual_profileA_lower_paired_fast Q X H W Fit
  · exact actual_136_A_low_mid_remaining_lower Q X H W Fit
  · exact actual_136_A_low_mid_full_upper_to_one Q X H W Fit

theorem actual_136_B_low_mid_all_fitted {q x y w : ℝ}
    (Q : Holds qBandB q) (X : Holds lowerX x) (Y : y∈Ioc (0:ℝ) 1) (XY : x≤y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.0005:ℝ)<genuinePaidPair profileB x y w := by
  have Q' := Q
  norm_num [Holds,qBandB,Rat.cast_ofScientific] at Q'
  have U : q∈Ioc (0:ℝ) 1 := ⟨by linarith [Q'.1],by linarith [Q'.2]⟩
  have qy := (actual_fitted_rate_between (lowerX_domain X) Y U XY W Fit).2
  have L : ((0.856:ℚ):ℝ)≤y := by norm_num [Rat.cast_ofScientific]; linarith [Q'.1,qy]
  rcases split_y L Y.2 with H|H|H
  · exact actual_profileB_lower_paired_fast Q X H W Fit
  · exact actual_136_B_low_mid_remaining_lower Q X H W Fit
  · exact actual_136_B_low_mid_full_upper_to_one Q X H W Fit

end FranklV22YZLateAllowance136LowMidAllFittedRates
#print axioms FranklV22YZLateAllowance136LowMidAllFittedRates.actual_136_A_low_mid_all_fitted
#print axioms FranklV22YZLateAllowance136LowMidAllFittedRates.actual_136_B_low_mid_all_fitted

