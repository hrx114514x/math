import Suite.FranklV22YZLateActualFittedEndpointDispatch
import Suite.FranklV22YZLateFastHybridCompactCover
import Suite.FranklV22YZLateAllowance136Mid45LowerTo88PaidEnds
import Suite.FranklV22YZLateAllowance136Upper40ToFittedQ
import Suite.FranklV22YZLateAllowance136Mid45LowerSeam

namespace FranklV22YZLateAllowance136Mid45AllFittedRates
open Real Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateAllowance136Mid45LowerTo88PaidEnds
  (lowerX lowerY actual_profileA_lower_paired_fast actual_profileB_lower_paired_fast)
open FranklV22YZLateAllowance136Upper40ToFittedQ
  (actual_136_A_upper_40_to_fitted_q actual_136_B_upper_40_to_fitted_q)
open FranklV22YZLateAllowance136WideUpperToOne (wholeUpperY)
open FranklV22YZLateActualFittedEndpointDispatch (actual_fitted_rate_between)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateAllowance136Mid45LowerSeam (yBand actual_136_A_mid45_remaining_lower actual_136_B_mid45_remaining_lower)

private theorem lowerX_domain {x : ℝ} (X : Holds lowerX x) : x∈Ioc (0:ℝ) 1 := by
  norm_num [Holds,lowerX,Rat.cast_ofScientific] at X
  exact ⟨by linarith [X.1],by linarith [X.2]⟩

private theorem split_y {ql : ℚ} {y : ℝ} (L : (ql:ℝ)≤y) (R : y≤1) :
    Holds (lowerY ql) y ∨ Holds yBand y ∨ Holds wholeUpperY y := by
  by_cases h : y≤(0.88:ℝ)
  · left
    simpa only [Holds,lowerY,Rat.cast_ofScientific] using And.intro L h
  by_cases k : y≤(0.90:ℝ)
  · right; left
    simpa only [Holds,yBand,Rat.cast_ofScientific] using And.intro (lt_of_not_ge h).le k
  · right; right
    simpa only [Holds,wholeUpperY,Rat.cast_ofScientific,Rat.cast_one] using And.intro (lt_of_not_ge k).le R

theorem actual_136_A_mid45_all_fitted {q x y w : ℝ}
    (Q : Holds qBandA q) (X : Holds lowerX x) (Y : y∈Ioc (0:ℝ) 1) (XY : x≤y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileA x y w := by
  have Q' := Q
  norm_num [Holds,qBandA,Rat.cast_ofScientific] at Q'
  have U : q∈Ioc (0:ℝ) 1 := ⟨by linarith [Q'.1],by linarith [Q'.2]⟩
  have qy := (actual_fitted_rate_between (lowerX_domain X) Y U XY W Fit).2
  have L : ((0.85:ℚ):ℝ)≤y := by norm_num [Rat.cast_ofScientific]; linarith [Q'.1,qy]
  rcases split_y L Y.2 with H|H|H
  · exact (by norm_num : (0:ℝ)<0.0005).trans
      (actual_profileA_lower_paired_fast Q X H W Fit)
  · exact (by norm_num : (0:ℝ)<0.0005).trans
      (actual_136_A_mid45_remaining_lower Q X H W Fit)
  · have LX : (0.40:ℝ)≤x := by
      simpa only [Holds,lowerX,Rat.cast_ofScientific] using X.1
    exact actual_136_A_upper_40_to_fitted_q Q LX XY H W Fit

theorem actual_136_B_mid45_all_fitted {q x y w : ℝ}
    (Q : Holds qBandB q) (X : Holds lowerX x) (Y : y∈Ioc (0:ℝ) 1) (XY : x≤y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileB x y w := by
  have Q' := Q
  norm_num [Holds,qBandB,Rat.cast_ofScientific] at Q'
  have U : q∈Ioc (0:ℝ) 1 := ⟨by linarith [Q'.1],by linarith [Q'.2]⟩
  have qy := (actual_fitted_rate_between (lowerX_domain X) Y U XY W Fit).2
  have L : ((0.856:ℚ):ℝ)≤y := by norm_num [Rat.cast_ofScientific]; linarith [Q'.1,qy]
  rcases split_y L Y.2 with H|H|H
  · exact (by norm_num : (0:ℝ)<0.0005).trans
      (actual_profileB_lower_paired_fast Q X H W Fit)
  · exact (by norm_num : (0:ℝ)<0.0005).trans
      (actual_136_B_mid45_remaining_lower Q X H W Fit)
  · have LX : (0.40:ℝ)≤x := by
      simpa only [Holds,lowerX,Rat.cast_ofScientific] using X.1
    exact actual_136_B_upper_40_to_fitted_q Q LX XY H W Fit

end FranklV22YZLateAllowance136Mid45AllFittedRates
#print axioms FranklV22YZLateAllowance136Mid45AllFittedRates.actual_136_A_mid45_all_fitted
#print axioms FranklV22YZLateAllowance136Mid45AllFittedRates.actual_136_B_mid45_all_fitted

