import Suite.FranklV22YZLateActualFittedEndpointDispatch
import Suite.FranklV22YZLateAllowance136LowX45To475Y85To873A
import Suite.FranklV22YZLateAllowance136Mid45To475LowerTo88PaidEndsB
import Suite.FranklV22YZLateAllowance136Mid45To475LowerSeamA
import Suite.FranklV22YZLateAllowance136Mid45To475LowerSeamB
import Suite.FranklV22YZLateAllowance136Upper40ToFittedQ

namespace FranklV22YZLateAllowance136Mid45To475AllFittedRates
open Real Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateAllowance136LowX45To475Y85To873A (xBand yLo actual_A_x45to475_y85to873)
open FranklV22YZLateAllowance136Mid45To475LowerTo88PaidEndsB (lowerY actual_profileB_lower_paired_fast)
open FranklV22YZLateAllowance136Mid45To475LowerSeamA (actual_136_A_mid45to475_remaining_lower)
open FranklV22YZLateAllowance136Mid45To475LowerSeamB (actual_136_B_mid45to475_remaining_lower)
open FranklV22YZLateAllowance136Upper40ToFittedQ
open FranklV22YZLateAllowance136WideUpperToOne (wholeUpperY)
open FranklV22YZLateActualFittedEndpointDispatch (actual_fitted_rate_between)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

private theorem xDomain {x : ℝ} (X : Holds xBand x) : x∈Ioc (0:ℝ) 1 ∧ (0.40:ℝ)≤x := by
  norm_num [Holds,xBand,Rat.cast_ofScientific] at X
  exact ⟨⟨by linarith [X.1],by linarith [X.2]⟩,by linarith [X.1]⟩

theorem actual_136_A_mid45to475_all_fitted {q x y w : ℝ}
    (Q : Holds qBandA q) (X : Holds xBand x) (Y : y∈Ioc (0:ℝ) 1) (XY : x≤y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileA x y w := by
  have Q' := Q
  norm_num [Holds,qBandA,Rat.cast_ofScientific] at Q'
  have U : q∈Ioc (0:ℝ) 1 := ⟨by linarith [Q'.1],by linarith [Q'.2]⟩
  have qy := (actual_fitted_rate_between (xDomain X).1 Y U XY W Fit).2
  by_cases H : (0.90:ℝ)≤y
  · exact actual_136_A_upper_40_to_fitted_q Q (xDomain X).2 XY
      (by simpa only [Holds,wholeUpperY,Rat.cast_ofScientific,Rat.cast_one] using And.intro H Y.2) W Fit
  by_cases L : y≤(0.873:ℝ)
  · have Hlo : (0.85:ℝ)≤y := by linarith [Q'.1,qy]
    exact actual_A_x45to475_y85to873 Q X
      (by simpa only [Holds,yLo,Rat.cast_ofScientific] using And.intro Hlo L) W Fit
  · refine (by norm_num : (0:ℝ)<0.0005).trans (actual_136_A_mid45to475_remaining_lower Q X ?_ W Fit)
    simpa only [Holds,FranklV22YZLateAllowance136Mid45To475LowerSeamA.yBand,Rat.cast_ofScientific]
      using And.intro (lt_of_not_ge L).le (lt_of_not_ge H).le

theorem actual_136_B_mid45to475_all_fitted {q x y w : ℝ}
    (Q : Holds qBandB q) (X : Holds xBand x) (Y : y∈Ioc (0:ℝ) 1) (XY : x≤y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair profileB x y w := by
  have Q' := Q
  norm_num [Holds,qBandB,Rat.cast_ofScientific] at Q'
  have U : q∈Ioc (0:ℝ) 1 := ⟨by linarith [Q'.1],by linarith [Q'.2]⟩
  have qy := (actual_fitted_rate_between (xDomain X).1 Y U XY W Fit).2
  by_cases H : (0.90:ℝ)≤y
  · exact actual_136_B_upper_40_to_fitted_q Q (xDomain X).2 XY
      (by simpa only [Holds,wholeUpperY,Rat.cast_ofScientific,Rat.cast_one] using And.intro H Y.2) W Fit
  by_cases L : y≤(0.88:ℝ)
  · have Hlo : (0.856:ℝ)≤y := by linarith [Q'.1,qy]
    refine (by norm_num : (0:ℝ)<0.0005).trans (actual_profileB_lower_paired_fast Q X ?_ W Fit)
    simpa only [Holds,lowerY,Rat.cast_ofScientific] using And.intro Hlo L
  · refine (by norm_num : (0:ℝ)<0.0005).trans (actual_136_B_mid45to475_remaining_lower Q X ?_ W Fit)
    simpa only [Holds,FranklV22YZLateAllowance136Mid45To475LowerSeamB.yBand,Rat.cast_ofScientific]
      using And.intro (lt_of_not_ge L).le (lt_of_not_ge H).le

end FranklV22YZLateAllowance136Mid45To475AllFittedRates
#print axioms FranklV22YZLateAllowance136Mid45To475AllFittedRates.actual_136_A_mid45to475_all_fitted
#print axioms FranklV22YZLateAllowance136Mid45To475AllFittedRates.actual_136_B_mid45to475_all_fitted

