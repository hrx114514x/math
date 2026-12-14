import Suite.FranklV22YZLateS30NearRight
import Suite.FranklV22YZLateAllowance136RightFitA875900
import Suite.FranklV22YZLateAllowance136RightFitB885900

namespace FranklV22YZLateS30RightTo90
open Set FranklV22YZIntervals FranklV22YZLateAllowance136ActualCompact
open FranklV22YZLateAllowance136OriginalSingletons
open FranklV22YZLateActualFittedEndpointDispatch (actual_fitted_rate_between)
open FranklV22YZLateS30NearRight
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

theorem actual_profileA_right_to90 {x y q w : ℝ}
    (HX : x∈Icc (0.85:ℝ) 0.85225) (Hxy : x≤y) (HY : y≤(0.90:ℝ))
    (HQ : Holds qBandA q) (W : w∈Icc (0:ℝ) 1)
    (FIT : w*A0 x+(1-w)*A0 y=A0 q) : 0<genuinePaidPair profileA x y w := by
  have X0 : x∈Ioc (0:ℝ) 1 := ⟨by linarith [HX.1],by linarith [HX.2]⟩
  have Y0 : y∈Ioc (0:ℝ) 1 := ⟨X0.1.trans_le Hxy,by linarith⟩
  have hq := HQ
  norm_num [Holds,qBandA,Rat.cast_ofScientific] at hq
  have Q0 : q∈Ioc (0:ℝ) 1 := ⟨by linarith [hq.1],by linarith [hq.2]⟩
  have B := actual_fitted_rate_between X0 Y0 Q0 Hxy W FIT
  by_cases h : y≤(0.875:ℝ)
  · exact actual_right_near_A HX ⟨(show (0.85:ℝ)≤q by linarith only [hq.1]).trans B.2,h⟩ W
  · have Xb : Holds FranklV22YZLateAllowance136RightFitA875900.upperX x := by
      simpa only [Holds,FranklV22YZLateAllowance136RightFitA875900.upperX,Rat.cast_ofScientific] using HX
    have Yb : Holds FranklV22YZLateAllowance136RightFitA875900.upperY y := by
      simpa only [Holds,FranklV22YZLateAllowance136RightFitA875900.upperY,Rat.cast_ofScientific]
        using (show y∈Icc (0.875:ℝ) 0.90 from ⟨(lt_of_not_ge h).le,HY⟩)
    exact FranklV22YZLateAllowance136RightFitA875900.original_136_A_right_fit_mid875900 HQ Xb Yb W FIT

theorem actual_profileB_right_to90 {x y q w : ℝ}
    (HX : x∈Icc (0.85:ℝ) 0.8595) (Hxy : x≤y) (HY : y≤(0.90:ℝ))
    (HQ : Holds qBandB q) (W : w∈Icc (0:ℝ) 1)
    (FIT : w*A0 x+(1-w)*A0 y=A0 q) : 0<genuinePaidPair profileB x y w := by
  have X0 : x∈Ioc (0:ℝ) 1 := ⟨by linarith [HX.1],by linarith [HX.2]⟩
  have Y0 : y∈Ioc (0:ℝ) 1 := ⟨X0.1.trans_le Hxy,by linarith⟩
  have hq := HQ
  norm_num [Holds,qBandB,Rat.cast_ofScientific] at hq
  have Q0 : q∈Ioc (0:ℝ) 1 := ⟨by linarith [hq.1],by linarith [hq.2]⟩
  have B := actual_fitted_rate_between X0 Y0 Q0 Hxy W FIT
  by_cases h : y≤(0.885:ℝ)
  · exact actual_right_near_B HX ⟨(show (0.856:ℝ)≤q by linarith only [hq.1]).trans B.2,h⟩ W
  · have Xb : Holds FranklV22YZLateAllowance136RightFitB885900.upperX x := by
      simpa only [Holds,FranklV22YZLateAllowance136RightFitB885900.upperX,Rat.cast_ofScientific] using HX
    have Yb : Holds FranklV22YZLateAllowance136RightFitB885900.upperY y := by
      simpa only [Holds,FranklV22YZLateAllowance136RightFitB885900.upperY,Rat.cast_ofScientific]
        using (show y∈Icc (0.885:ℝ) 0.90 from ⟨(lt_of_not_ge h).le,HY⟩)
    exact FranklV22YZLateAllowance136RightFitB885900.original_136_B_right_fit_mid885900 HQ Xb Yb W FIT

end FranklV22YZLateS30RightTo90
#print axioms FranklV22YZLateS30RightTo90.actual_profileA_right_to90
#print axioms FranklV22YZLateS30RightTo90.actual_profileB_right_to90

