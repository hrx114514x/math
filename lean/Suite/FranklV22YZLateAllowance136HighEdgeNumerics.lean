import Suite.FranklV22YZLateAllowance136ActualCompact
import Suite.FranklV22YZLateAllowance136OriginalSingletons
import Suite.FranklV22YZEarlyDirectedFull

namespace FranklV22YZLateAllowance136HighEdgeNumerics
open Real Set
open FranklV22YZIntervals FranklV22YZEarlyActualJet
open FranklV22YZLateAtomBox (A0Box)
open FranklV22YZLateWeightBox (intersectUnit)
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateAllowance136ActualCompact
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZEarlyDirectedFull (left right)

def smallRateCore : QInterval := ⟨0.135,0.20⟩
def highEdge : QInterval := ⟨0.999,1⟩
def oneI := point 1
def twoI := point 2
def gammaI := point 0.2224

def constrainedSiteBox (r : Row) (B : RowI) (X AX AXX : QInterval) : QInterval :=
  let m := point r.m
  let twoPart := add (rmul (rdiv X m) (sub AXX B.nK)) (rdiv (rmul (sqI (point r.tau)) m) X)
  add (sub (add (rmul B.nA AXX) (rmul gammaI twoPart)) (rmul B.nB AX))
    (rdiv (rmul (point r.eta) m) X)

def highDerivativeCheck (r : Row) (B : RowI) (AQ X Y : QInterval) : Bool :=
  match A0Box X,A0Box Y,A0Box (sqI X),A0Box (sqI Y),A0Box (rmul X Y) with
  | some AX,some AY,some AXX,some AYY,some AXY =>
    let D := sub AX AY
    if 0<D.lo ∧ AYY.hi≤B.nK.lo ∧ 0<X.lo ∧ 0<Y.lo ∧ 0<r.m ∧ 0<(sqI Y).lo ∧ 0<(rmul (sqI Y) Y).lo then
      let W := intersectUnit (rdiv (sub AQ AY) D)
      let w := sub oneI W
      let γy := rdiv (rmul gammaI Y) (point r.m)
      let C0 := rdiv (rmul twoI (add (rmul B.nA w) γy)) (rmul (sqI Y) Y)
      let SX := constrainedSiteBox r B X AX AXX
      let SY := constrainedSiteBox r B Y AY AYY
      let Gap := sub (sub (rmul twoI AXY) AXX) AYY
      let Balance := add (sub SX SY) (rmul (rmul B.nA (sub oneI (rmul twoI W))) Gap)
      let C1 := sub C0 (rdiv (add B.nB (rdiv (point Balance.hi) D)) (sqI Y))
      let rem := sub (add (rmul C0 (point 0.694))
        (rmul gammaI (sub (rdiv (sub AYY B.nK) (point r.m)) (rdiv (rmul (sqI (point r.tau)) (point r.m)) (sqI Y)))))
        (rdiv (rmul twoI (rmul B.nA W)) Y)
      decide (0≤C0.lo ∧ 0≤C1.lo ∧ rem.hi-6.89*C1.lo≤0)
    else false
  | _,_,_,_,_=>false

def highDerivativeCover (r : Row) (B : RowI) (AQ Y : QInterval) : ℕ→QInterval→Bool
  | 0,X=>highDerivativeCheck r B AQ X Y
  | n+1,X=>highDerivativeCheck r B AQ X Y ||
      (highDerivativeCover r B AQ Y n (left X) && highDerivativeCover r B AQ Y n (right X))

def highDerivativeBand (r : Row) (Q : QInterval) (n : ℕ) : Bool :=
  match rowIntervals r,A0Box Q with
  | some B,some AQ=>highDerivativeCover r B AQ highEdge n smallRateCore
  | _,_=>false

theorem actual_profileA_high_numeric : highDerivativeBand profileA qBandA 10=true := by native_decide
theorem actual_profileB_high_numeric : highDerivativeBand profileB qBandB 10=true := by native_decide

end FranklV22YZLateAllowance136HighEdgeNumerics
#print axioms FranklV22YZLateAllowance136HighEdgeNumerics.actual_profileA_high_numeric
#print axioms FranklV22YZLateAllowance136HighEdgeNumerics.actual_profileB_high_numeric
