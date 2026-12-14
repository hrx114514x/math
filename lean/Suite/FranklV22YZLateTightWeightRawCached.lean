import Suite.FranklV22YZLateTightWeightRawPaidPair
import Suite.FranklV22YZEarlyDirectedFull

namespace FranklV22YZLateTightWeightRawCached
open Real Set
open FranklV22YZIntervals FranklV22YZEarlyActualJet
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateFastDirectedCoordinate (fastA0Box)
open FranklV22YZLateTightWeightRawPaidPair (atomRow pairRowAt)
open FranklV22YZLateFastRawAtom (atomSiteLower)
open FranklV22YZLateFittedWeightTightBox (weightFrom)
open FranklV22YZLateFastRawGram (exactGapLower exactGramPairEvalLower)
open FranklV22YZLatePaidPairBox (rationalBend)
open FranklV22YZEarlyDirectedFull (left right box_cases)

structure Axis where
  coord : Option QInterval
  site : Option ℚ
  lowEdgeSq : Option QInterval
  highEdgeSq : Option QInterval

def mkAxis (r : Row) (B : RowI) (X : QInterval) : Axis :=
  ⟨fastA0Box X,atomRow r B X,fastA0Box (point (X.lo*X.lo)),fastA0Box (point (X.hi*X.hi))⟩

def gapFrom (X Y : QInterval) (ax ay : Axis) : ℚ :=
  if 0<X.hi ∧ X.hi≤Y.lo ∧ Y.lo≤1 then
    match fastA0Box (point (X.hi*Y.lo)),ax.highEdgeSq,ay.lowEdgeSq with
    | some C,some A,some B=>max 0 (2*C.lo-A.hi-B.hi)
    | _,_,_=>0
  else 0

def rawPair (B : RowI) (AQ : Option QInterval) (X Y : QInterval) (ax ay : Axis) : Option ℚ := do
  let f ← ax.site
  let g ← ay.site
  let W := weightFrom AQ ax.coord ay.coord
  let R := max 0 B.nA.lo * gapFrom X Y ax ay
  return B.nBase.lo+min (rationalBend f g R W.lo) (rationalBend f g R W.hi)

theorem rawPair_eq (r : Row) (B : RowI) (Q X Y : QInterval) :
    rawPair B (fastA0Box Q) X Y (mkAxis r B X) (mkAxis r B Y) = pairRowAt r B Q X Y := rfl

end FranklV22YZLateTightWeightRawCached
#print axioms FranklV22YZLateTightWeightRawCached.rawPair_eq

