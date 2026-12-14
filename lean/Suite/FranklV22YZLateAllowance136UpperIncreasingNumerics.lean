import Suite.FranklV22YZLateAllowance136HighEdgeNumerics
import Suite.FranklV22YZLateActualRateBranchJet
import Suite.FranklV22YZLateAllowance136ActualMiddleCoverCore
import Suite.FranklV22YZEarlyDirectedFull

namespace FranklV22YZLateAllowance136UpperIncreasingNumerics
open Real Set
open FranklV22YZIntervals FranklV22YZEarlyActualJet
open FranklV22YZLateAtomBox (A0Box)
open FranklV22YZLateActualRateBranchJet (coordDerivBox)
open FranklV22YZLateWeightBox (intersectUnit)
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateAllowance136ActualCompact
open FranklV22YZLateAllowance136ActualMiddleCompact (midX)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZEarlyDirectedFull (left right)
open FranklV22YZLateAllowance136HighEdgeNumerics (constrainedSiteBox oneI twoI gammaI)

def topY : QInterval := ⟨0.999,1⟩

def derivativeCell (r : Row) (B : RowI) (AQ X Y : QInterval) : Bool :=
  match A0Box X,A0Box Y,A0Box (sqI X),A0Box (sqI Y),A0Box (rmul X Y),
      atomRow r B X,coordDerivBox (rmul X Y) with
  | some AX,some AY,some AXX,some AYY,some AXY,some SXl,some DXy =>
    let D := sub AX AY
    if 0<D.lo ∧ AYY.hi≤B.nK.lo ∧ 0<X.lo ∧ 0<Y.lo ∧ 0<r.m ∧
        0<(sqI Y).lo ∧ 0<(rmul (sqI Y) Y).lo then
      let W := intersectUnit (rdiv (sub AQ AY) D)
      let w := sub oneI W
      let γy := rdiv (rmul gammaI Y) (point r.m)
      let C0 := rdiv (rmul twoI (add (rmul B.nA w) γy)) (rmul (sqI Y) Y)
      let SY := constrainedSiteBox r B Y AY AYY
      let Gap := sub (sub (rmul twoI AXY) AXX) AYY
      let Bala := add (sub (point SXl) SY) (rmul (rmul B.nA (sub oneI (rmul twoI W))) Gap)
      let C1 := sub C0 (rdiv (add B.nB (rdiv (point Bala.lo) D)) (sqI Y))
      let R0 := add (rmul C0 (point 0.67))
        (rmul gammaI (sub (rdiv (sub AYY B.nK) (point r.m)) (rdiv (rmul (sqI (point r.tau)) (point r.m)) (sqI Y))))
      let R := add (sub R0 (rdiv (rmul (point r.eta) (point r.m)) (sqI Y)))
        (rmul (rmul (rmul (rmul twoI B.nA) W) X) DXy)
      decide (0≤C0.lo ∧ C1.hi≤0 ∧ 0≤R.lo-6.89*C1.hi)
    else false
  | _,_,_,_,_,_,_=>false

def derivativeCover (r : Row) (B : RowI) (AQ : QInterval) : ℕ→QInterval→QInterval→Bool
  | 0,X,Y=>derivativeCell r B AQ X Y
  | n+1,X,Y=>derivativeCell r B AQ X Y ||
    if Y.hi-Y.lo≤X.hi-X.lo then
      derivativeCover r B AQ n (left X) Y && derivativeCover r B AQ n (right X) Y
    else derivativeCover r B AQ n X (left Y) && derivativeCover r B AQ n X (right Y)

def derivativeBand (r : Row) (Q : QInterval) (n : ℕ) : Bool :=
  match rowIntervals r,A0Box Q with
  | some B,some AQ=>derivativeCover r B AQ n midX topY
  | _,_=>false

set_option maxRecDepth 8000 in
theorem upper_middle_A_increasing_numeric : derivativeBand profileA qBandA 12=true := by native_decide
set_option maxRecDepth 8000 in
theorem upper_middle_B_increasing_numeric : derivativeBand profileB qBandB 12=true := by native_decide

def anchorY : QInterval := point 0.999

def anchorCell (r : Row) (B : RowI) (Q X : QInterval) : Bool :=
  match pairRowAt r B Q X anchorY with
  | some l=>decide ((0.002:ℚ)<l)
  | none=>false

def anchorCover (r : Row) (B : RowI) (Q : QInterval) : ℕ→QInterval→Bool
  | 0,X=>anchorCell r B Q X
  | n+1,X=>anchorCell r B Q X ||
    (anchorCover r B Q n (left X) && anchorCover r B Q n (right X))

def anchorBand (r : Row) (Q : QInterval) : Bool :=
  match rowIntervals r with
  | some B=>anchorCover r B Q 10 midX
  | none=>false

theorem actual_136_upper_mid_anchorA_numeric : anchorBand profileA qBandA=true := by native_decide
theorem actual_136_upper_mid_anchorB_numeric : anchorBand profileB qBandB=true := by native_decide

end FranklV22YZLateAllowance136UpperIncreasingNumerics
#print axioms FranklV22YZLateAllowance136UpperIncreasingNumerics.upper_middle_A_increasing_numeric
#print axioms FranklV22YZLateAllowance136UpperIncreasingNumerics.upper_middle_B_increasing_numeric

#print axioms FranklV22YZLateAllowance136UpperIncreasingNumerics.actual_136_upper_mid_anchorA_numeric
#print axioms FranklV22YZLateAllowance136UpperIncreasingNumerics.actual_136_upper_mid_anchorB_numeric
