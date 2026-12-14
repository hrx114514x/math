import Suite.FranklV22YZLateFastActualCompactCenterRows
import Suite.FranklV22YZLateFastDirectedCoordinate
import Suite.FranklV22YZEarlyActualCenter

namespace FranklV22YZLateFastAxisCachedCenterRows
open Real Set
open FranklV22YZIntervals FranklV22YZEarlyActualJet
open FranklV22YZEarlyActualCenter (centered)
open FranklV22YZLateFastActualCompactCenterRows (rowActualSite rowPairGP rowPairCenter centerPoint)
open FranklV22YZLateFastDirectedCoordinate (fastA0Box fastCoordDerivBox)
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateOriginalPairGradientBox (GradientBox GP)

structure Axis where
  a : Option QInterval
  aa : Option QInterval
  d : Option QInterval
  dd : Option QInterval
  site : Option (QInterval × QInterval)

def mkAxis (r : Row) (B : RowI) (X : QInterval) : Axis :=
  ⟨fastA0Box X,fastA0Box (sqI X),fastCoordDerivBox X,fastCoordDerivBox (sqI X),rowActualSite r B X⟩

def cachedRowPairGP (B : RowI) (AQ X Y : QInterval) (dx dy : Axis) : Option GradientBox := do
  if 0<X.lo ∧ X.hi<1 ∧ 0<Y.lo ∧ Y.hi<1 then
    let ax ← dx.a
    let ay ← dy.a
    if 0<(sub ax ay).lo then
      let XY := rmul X Y
      let axx ← dx.aa
      let ayy ← dy.aa
      let axy ← fastA0Box XY
      let dx0 ← dx.d
      let dy0 ← dy.d
      let dxx ← dx.dd
      let dyy ← dy.dd
      let dxy ← fastCoordDerivBox XY
      let sx ← dx.site
      let sy ← dy.site
      return GP B.nA AQ B.nBase X Y ax ay axx ayy axy dx0 dy0 dxx dyy dxy sx.1 sy.1 sx.2 sy.2
    else none
  else none

structure AxisBoth where
  spread : Axis
  atCenter : Axis

def mkAxisBoth (r : Row) (B : RowI) (X : QInterval) : AxisBoth :=
  ⟨mkAxis r B X,mkAxis r B (point (centerPoint X))⟩

def cachedRowPairCenter (B : RowI) (AQ X Y : QInterval) (dx dy : AxisBoth) : Option ℚ := do
  let C ← cachedRowPairGP B AQ (point (centerPoint X)) (point (centerPoint Y)) dx.atCenter dy.atCenter
  let R ← cachedRowPairGP B AQ X Y dx.spread dy.spread
  return (centered C.value R.dx R.dy X Y (centerPoint X) (centerPoint Y)).lo

theorem cachedRowPairGP_eq (r : Row) (B : RowI) (AQ X Y : QInterval) :
    cachedRowPairGP B AQ X Y (mkAxis r B X) (mkAxis r B Y)=rowPairGP r B AQ X Y := rfl

theorem cachedRowPairCenter_eq (r : Row) (B : RowI) (AQ X Y : QInterval) :
    cachedRowPairCenter B AQ X Y (mkAxisBoth r B X) (mkAxisBoth r B Y)=rowPairCenter r B AQ X Y := rfl

end FranklV22YZLateFastAxisCachedCenterRows
#print axioms FranklV22YZLateFastAxisCachedCenterRows.cachedRowPairCenter_eq
