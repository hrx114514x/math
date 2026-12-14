import Suite.FranklV22YZLateAllowance136GeneralTopIncreasing
import Suite.FranklV22YZLateAllowance136FastCentralLeftUpperStrip

namespace FranklV22YZLateAllowance136FastCentralLeftIncreasedTop
open Real Set FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateAllowance136TailCoverage (coarseRowCheck coarseRowCheck_sound)
open FranklV22YZLateAllowance136FastCentralLeftUpperStrip (midX aboveY actual_136_central_left_upperA actual_136_central_left_upperB)
open FranklV22YZLateAllowance136UpperIncreasingNumerics (topY)
open FranklV22YZLateAllowance136UpperIncreasingJoin (paidPair)
open FranklV22YZLateAllowance136GeneralTopIncreasing
open FranklV22YZLateActualPairDerivative (weight)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZLateFirstOuterConfig (trueDelta)
open FranklV22YZEarlyTangent (A0)

theorem fast_central_left_closed_top_A_numeric : derivativeBandOn profileA qBandA midX 12=true := by native_decide
theorem fast_central_left_closed_top_B_numeric : derivativeBandOn profileB qBandB midX 12=true := by native_decide

private theorem configA : coarseRowCheck profileA=true := by native_decide
private theorem configB : coarseRowCheck profileB=true := by native_decide

private theorem transfer {r : FranklV22YZLateOuterRowCoefficients.Row} {Q : QInterval}
    {q x y w L : ℝ} (M : (r.m:ℝ)∈Ioo 0 1)
    (D0 : 0≤trueDelta) (R0 : 0≤(r.tau:ℝ)^2-trueDelta*0.09/(r.m:ℝ)^2)
    (HQ : Holds Q q) (Q0 : q∈Ioc (0:ℝ) 1) (QL : x≤q) (QH : q≤(0.999:ℝ))
    (HX : Holds midX x) (HY : Holds topY y) (Fit : w*A0 x+(1-w)*A0 y=A0 q)
    (H : derivativeBandOn r Q midX 12=true)
    (left : ∀ v, v∈Icc (0:ℝ) 1 → v*A0 x+(1-v)*A0 (0.999:ℝ)=A0 q →
      L<paidPair r x 0.999 v) :
    L<paidPair r x y w := by
  have X := HX
  norm_num [Holds,midX,Rat.cast_ofScientific] at X
  have X0 : x∈Ioc (0:ℝ) 1 := ⟨by linarith [X.1],by linarith [X.2]⟩
  have E : (0.999:ℝ)∈Ioc (0:ℝ) 1 := by norm_num
  have xe : x<(0.999:ℝ) := by linarith [X.2]
  have P : 0<A0 x-A0 (0.999:ℝ) :=
    sub_pos.mpr (FranklV22YZLateActualFitWindowEndpoint.actual_A0_strict_closed X0 E xe)
  let v := weight (A0 q) x (0.999:ℝ)
  have W : v∈Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr
    (FranklV22YZLateAtomBox.A0_antitone_closed Q0 E QH)) P.le,
    (div_le_one P).2 (sub_le_sub_right (FranklV22YZLateAtomBox.A0_antitone_closed X0 Q0 QL) _)⟩
  have VF : v*A0 x+(1-v)*A0 (0.999:ℝ)=A0 q := by
    have HF := div_mul_cancel₀ (A0 q-A0 (0.999:ℝ)) P.ne'
    change v*(A0 x-A0 (0.999:ℝ))=A0 q-A0 (0.999:ℝ) at HF
    linear_combination HF
  exact (left v W VF).trans_le
    (actual_top_rectangle_from_lower_y_boundary 12 M X0 Q0 QL QH D0 R0 HQ HX HY H Fit)

theorem actual_136_central_left_top_A {q x y w : ℝ}
    (HQ : Holds qBandA q) (HX : Holds midX x) (HY : Holds topY y)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q) : (0.0005:ℝ)<paidPair profileA x y w := by
  have X := HX
  have Q := HQ
  norm_num [Holds,midX,qBandA,Rat.cast_ofScientific] at X Q
  have Q0 : q∈Ioc (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have QL : x≤q := by linarith [X.2,Q.1]
  have QH : q≤(0.999:ℝ) := by linarith [Q.2]
  have M : (profileA.m:ℝ)∈Ioo 0 1 := by norm_num [profileA,Rat.cast_ofScientific]
  obtain ⟨_,_,_,_,_,_,D0,D1⟩ := coarseRowCheck_sound M configA
  have R0 : 0≤(profileA.tau:ℝ)^2-trueDelta*0.09/(profileA.m:ℝ)^2 := by
    norm_num [profileA,Rat.cast_ofScientific] at D1 ⊢
    nlinarith [D1]
  exact transfer M D0 R0 HQ Q0 QL QH HX HY Fit fast_central_left_closed_top_A_numeric
    (fun v W F => actual_136_central_left_upperA HQ HX (by norm_num [Holds,aboveY,Rat.cast_ofScientific]) W F)

theorem actual_136_central_left_top_B {q x y w : ℝ}
    (HQ : Holds qBandB q) (HX : Holds midX x) (HY : Holds topY y)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q) : (0.001:ℝ)<paidPair profileB x y w := by
  have X := HX
  have Q := HQ
  norm_num [Holds,midX,qBandB,Rat.cast_ofScientific] at X Q
  have Q0 : q∈Ioc (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have QL : x≤q := by linarith [X.2,Q.1]
  have QH : q≤(0.999:ℝ) := by linarith [Q.2]
  have M : (profileB.m:ℝ)∈Ioo 0 1 := by norm_num [profileB,Rat.cast_ofScientific]
  obtain ⟨_,_,_,_,_,_,D0,D1⟩ := coarseRowCheck_sound M configB
  have R0 : 0≤(profileB.tau:ℝ)^2-trueDelta*0.09/(profileB.m:ℝ)^2 := by
    norm_num [profileB,Rat.cast_ofScientific] at D1 ⊢
    nlinarith [D1]
  exact transfer M D0 R0 HQ Q0 QL QH HX HY Fit fast_central_left_closed_top_B_numeric
    (fun v W F => actual_136_central_left_upperB HQ HX (by norm_num [Holds,aboveY,Rat.cast_ofScientific]) W F)

end FranklV22YZLateAllowance136FastCentralLeftIncreasedTop
#print axioms FranklV22YZLateAllowance136FastCentralLeftIncreasedTop.actual_136_central_left_top_A
#print axioms FranklV22YZLateAllowance136FastCentralLeftIncreasedTop.actual_136_central_left_top_B

