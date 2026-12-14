import Suite.FranklV22YZLateOriginalPairGradientBox
import Suite.FranklV22YZLateGuardedFirstAtomicSiteJet
import Suite.FranklV22YZLateFastDirectedCoordinate
import Suite.FranklV22YZLateOuterRowCoefficients
import Suite.FranklV22YZEarlyDirectedFull

namespace FranklV22YZLateGuardedFirstPairCenter
open Real Set
open FranklV22YZIntervals FranklV22YZEarlyActualJet
open FranklV22YZEarlyActualCenter (centered actual_two_axis_centered_range)
open FranklV22YZLateGuardedFirstAtomicSiteJet (actualSiteJet actualSiteJet_sound)
open FranklV22YZLateFastDirectedCoordinate
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateOriginalPairGradientBox (GradientBox GP GP_exact_sound)
open FranklV22YZEarlyDirectedFull (left right)
open FranklV22YZLateActualBivariateRateCenter (F exact_rate_dx exact_rate_dy)
open FranklV22YZLateActualPairDerivative (weight gap)
open FranklV22YZLateOuterPairBoxes (atomicSite)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZLateOuterNumerator (beta offset)
open FranklV22YZLateFirstOuterConfig (trueK trueDelta)
open FranklV22YZEarlyRawTransfer (sourceΓ)

def gamma : QInterval := point 0.2224

def rowActualSite (r : Row) (B : RowI) (X : QInterval) : Option (QInterval×QInterval) :=
  actualSiteJet B.nA gamma (point r.m) B.nK (point r.tau) B.nD B.nB (point r.eta) X

def rowPairGP (r : Row) (B : RowI) (AQ X Y : QInterval) : Option GradientBox := do
  if 0<X.lo ∧ X.hi<1 ∧ 0<Y.lo ∧ Y.hi<1 then
    let ax ← fastA0Box X
    let ay ← fastA0Box Y
    if 0<(sub ax ay).lo then
      let XX := sqI X
      let YY := sqI Y
      let XY := rmul X Y
      let axx ← fastA0Box XX
      let ayy ← fastA0Box YY
      let axy ← fastA0Box XY
      let dx ← fastCoordDerivBox X
      let dy ← fastCoordDerivBox Y
      let dxx ← fastCoordDerivBox XX
      let dyy ← fastCoordDerivBox YY
      let dxy ← fastCoordDerivBox XY
      let sx ← rowActualSite r B X
      let sy ← rowActualSite r B Y
      return GP B.nA AQ B.nBase X Y ax ay axx ayy axy dx dy dxx dyy dxy sx.1 sy.1 sx.2 sy.2
    else none
  else none

def centerPoint (X : QInterval) : ℚ := (X.lo+X.hi)/2

def rowPairCenter (r : Row) (B : RowI) (AQ X Y : QInterval) : Option ℚ := do
  let C ← rowPairGP r B AQ (point (centerPoint X)) (point (centerPoint Y))
  let R ← rowPairGP r B AQ X Y
  return (centered C.value R.dx R.dy X Y (centerPoint X) (centerPoint Y)).lo

noncomputable def score (r : Row) (q : ℝ) : ℝ→ℝ→ℝ :=
  F (indepWeight (r.m:ℝ)) (A0 q)
    (sourceΓ*(trueK-(r.tau:ℝ)^2)-offset r.allowance (r.m:ℝ)/(r.m:ℝ)^2-(r.eta:ℝ))
    (atomicSite (indepWeight (r.m:ℝ)) sourceΓ (r.m:ℝ) trueK (r.tau:ℝ) trueDelta
      (beta/(r.m:ℝ)) (r.eta:ℝ))


end FranklV22YZLateGuardedFirstPairCenter
