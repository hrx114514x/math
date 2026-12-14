import Suite.FranklV22YZLateAllowance136Central2085
import Suite.FranklV22YZLateAllowance136RightFitAUpper94
import Suite.FranklV22YZLateAllowance136RightFitBUpper94

namespace FranklV22YZLateAllowance136Central20ToQ
open Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateAllowance136MiddleFast (Yband)
open FranklV22YZLateAllowance136Central2085 (wholeCentralX actual_136_A_central_20_85 actual_136_B_central_20_85)
open FranklV22YZLateAllowance136RightFitAUpper94 (original_136_A_right_fit_upper94)
open FranklV22YZLateAllowance136RightFitBUpper94 (original_136_B_right_fit_upper94)
open FranklV22YZLateActualFittedEndpointDispatch (actual_fitted_rate_between)
open FranklV22YZLateFastCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

private theorem unit_rates {x y : ℝ} (L : (0.20:ℝ)≤x) (XY : x≤y) (Y : Holds Yband y) :
    x∈Ioc (0:ℝ) 1 ∧ y∈Ioc (0:ℝ) 1 := by
  have H : (0.90:ℝ)≤y ∧ y≤(0.94:ℝ) := by
    simpa only [Holds,Yband,Rat.cast_ofScientific] using Y
  have Y0 : y∈Ioc (0:ℝ) 1 := ⟨by linarith [H.1],by linarith [H.2]⟩
  exact ⟨⟨by linarith only [L],XY.trans Y0.2⟩,Y0⟩

theorem actual_136_A_central_20_to_fitted_q {q x y w : ℝ}
    (Q : Holds qBandA q) (L : (0.20:ℝ)≤x) (XY : x≤y) (Y : Holds Yband y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    0 < genuinePaidPair profileA x y w := by
  obtain ⟨X0,Y0⟩:=unit_rates L XY Y
  have Q' : (0.85:ℝ)≤q ∧ q≤(0.85225:ℝ) := by
    simpa only [Holds,qBandA,Rat.cast_ofScientific] using Q
  have Q0 : q∈Ioc (0:ℝ) 1 := ⟨by linarith [Q'.1],by linarith [Q'.2]⟩
  have XQ := (actual_fitted_rate_between X0 Y0 Q0 XY W Fit).1
  by_cases H : x≤(0.85:ℝ)
  · have X : Holds wholeCentralX x := by
      simpa only [Holds,wholeCentralX,Rat.cast_ofScientific] using And.intro L H
    exact actual_136_A_central_20_85 Q X Y W Fit
  · have X : Holds FranklV22YZLateAllowance136RightFitAUpper94.upperX x := by
      simpa only [Holds,FranklV22YZLateAllowance136RightFitAUpper94.upperX,Rat.cast_ofScientific] using
        And.intro (lt_of_not_ge H).le (XQ.trans Q'.2)
    exact original_136_A_right_fit_upper94 Q X Y W Fit

theorem actual_136_B_central_20_to_fitted_q {q x y w : ℝ}
    (Q : Holds qBandB q) (L : (0.20:ℝ)≤x) (XY : x≤y) (Y : Holds Yband y)
    (W : w∈Icc (0:ℝ) 1) (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    0 < genuinePaidPair profileB x y w := by
  obtain ⟨X0,Y0⟩:=unit_rates L XY Y
  have Q' : (0.856:ℝ)≤q ∧ q≤(0.8595:ℝ) := by
    simpa only [Holds,qBandB,Rat.cast_ofScientific] using Q
  have Q0 : q∈Ioc (0:ℝ) 1 := ⟨by linarith [Q'.1],by linarith [Q'.2]⟩
  have XQ := (actual_fitted_rate_between X0 Y0 Q0 XY W Fit).1
  by_cases H : x≤(0.85:ℝ)
  · have X : Holds wholeCentralX x := by
      simpa only [Holds,wholeCentralX,Rat.cast_ofScientific] using And.intro L H
    exact actual_136_B_central_20_85 Q X Y W Fit
  · have X : Holds FranklV22YZLateAllowance136RightFitBUpper94.upperX x := by
      simpa only [Holds,FranklV22YZLateAllowance136RightFitBUpper94.upperX,Rat.cast_ofScientific] using
        And.intro (lt_of_not_ge H).le (XQ.trans Q'.2)
    exact original_136_B_right_fit_upper94 Q X Y W Fit

#print axioms actual_136_A_central_20_to_fitted_q
#print axioms actual_136_B_central_20_to_fitted_q
end FranklV22YZLateAllowance136Central20ToQ
