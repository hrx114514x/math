import Suite.FranklV22YZLateAllowance136UpperIncreasingJoin

namespace FranklV22YZLateAllowance136ClosedTopMiddle
open Real Set
open FranklV22YZIntervals
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136ActualMiddleCompact (midX)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateAllowance136UpperIncreasingNumerics
open FranklV22YZLateAllowance136UpperIncreasingJoin (paidPair actual_closed_top_collar)
open FranklV22YZLateAllowance136TailCoverage (coarseRowCheck coarseRowCheck_sound)
open FranklV22YZLateFirstOuterConfig (trueDelta)
open FranklV22YZEarlyTangent (A0)

private theorem configA : coarseRowCheck profileA=true := by native_decide
private theorem configB : coarseRowCheck profileB=true := by native_decide

theorem actual_profileA_upper_middle_collar {q x y w : ℝ}
    (HQ : Holds qBandA q) (HX : Holds midX x) (HY : Holds topY y)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.002:ℝ)<paidPair profileA x y w := by
  have X := HX
  have Q := HQ
  norm_num [Holds,midX,qBandA,Rat.cast_ofScientific] at X Q
  have X0 : x∈Ioc (0:ℝ) 1 := ⟨by linarith [X.1],by linarith [X.2]⟩
  have Q0 : q∈Ioc (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have XQ : x≤q := by linarith [X.2,Q.1]
  have QE : q≤0.999 := by linarith [Q.2]
  have XE : x<0.999 := by linarith [X.2]
  have M : (profileA.m:ℝ)∈Ioo 0 1 := by norm_num [profileA,Rat.cast_ofScientific]
  obtain ⟨a0,_,_,_,_,_,d0,d1⟩ := coarseRowCheck_sound M configA
  have root : 0≤(profileA.tau:ℝ)^2-trueDelta*0.09/(profileA.m:ℝ)^2 := by
    norm_num [profileA,Rat.cast_ofScientific]
    linarith only [d1]
  exact actual_closed_top_collar M ((by norm_num : (0:ℝ)≤1).trans a0)
    X0 Q0 XQ QE XE d0 root HQ HX HY upper_middle_A_increasing_numeric actual_136_upper_mid_anchorA_numeric Fit

theorem actual_profileB_upper_middle_collar {q x y w : ℝ}
    (HQ : Holds qBandB q) (HX : Holds midX x) (HY : Holds topY y)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.002:ℝ)<paidPair profileB x y w := by
  have X := HX
  have Q := HQ
  norm_num [Holds,midX,qBandB,Rat.cast_ofScientific] at X Q
  have X0 : x∈Ioc (0:ℝ) 1 := ⟨by linarith [X.1],by linarith [X.2]⟩
  have Q0 : q∈Ioc (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  have XQ : x≤q := by linarith [X.2,Q.1]
  have QE : q≤0.999 := by linarith [Q.2]
  have XE : x<0.999 := by linarith [X.2]
  have M : (profileB.m:ℝ)∈Ioo 0 1 := by norm_num [profileB,Rat.cast_ofScientific]
  obtain ⟨a0,_,_,_,_,_,d0,d1⟩ := coarseRowCheck_sound M configB
  have root : 0≤(profileB.tau:ℝ)^2-trueDelta*0.09/(profileB.m:ℝ)^2 := by
    norm_num [profileB,Rat.cast_ofScientific]
    linarith only [d1]
  exact actual_closed_top_collar M ((by norm_num : (0:ℝ)≤1).trans a0)
    X0 Q0 XQ QE XE d0 root HQ HX HY upper_middle_B_increasing_numeric actual_136_upper_mid_anchorB_numeric Fit

end FranklV22YZLateAllowance136ClosedTopMiddle
#print axioms FranklV22YZLateAllowance136ClosedTopMiddle.actual_profileA_upper_middle_collar
#print axioms FranklV22YZLateAllowance136ClosedTopMiddle.actual_profileB_upper_middle_collar
