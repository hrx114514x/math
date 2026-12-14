import Suite.FranklV22YZLateGuardedFirstPairCenter
import Suite.FranklV22YZLateFastAxisCachedCenterRows

namespace FranklV22YZLateGuardedFirstAxisCache
open FranklV22YZIntervals FranklV22YZEarlyActualJet
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateFastDirectedCoordinate (fastA0Box fastCoordDerivBox)
open FranklV22YZLateFastAxisCachedCenterRows (Axis AxisBoth cachedRowPairGP cachedRowPairCenter)
open FranklV22YZLateGuardedFirstPairCenter (rowActualSite rowPairGP rowPairCenter centerPoint)

def mkAxis (r : Row) (B : RowI) (X : QInterval) : Axis :=
  ⟨fastA0Box X,fastA0Box (sqI X),fastCoordDerivBox X,fastCoordDerivBox (sqI X),rowActualSite r B X⟩

def mkAxisBoth (r : Row) (B : RowI) (X : QInterval) : AxisBoth :=
  ⟨mkAxis r B X,mkAxis r B (point (centerPoint X))⟩

theorem cachedRowPairGP_eq (r : Row) (B : RowI) (AQ X Y : QInterval) :
    cachedRowPairGP B AQ X Y (mkAxis r B X) (mkAxis r B Y)=rowPairGP r B AQ X Y := rfl

theorem cachedRowPairCenter_eq (r : Row) (B : RowI) (AQ X Y : QInterval) :
    cachedRowPairCenter B AQ X Y (mkAxisBoth r B X) (mkAxisBoth r B Y)=rowPairCenter r B AQ X Y := rfl

end FranklV22YZLateGuardedFirstAxisCache
#print axioms FranklV22YZLateGuardedFirstAxisCache.cachedRowPairGP_eq
#print axioms FranklV22YZLateGuardedFirstAxisCache.cachedRowPairCenter_eq
