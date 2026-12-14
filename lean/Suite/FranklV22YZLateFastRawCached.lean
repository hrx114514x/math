import Suite.FranklV22YZLateFastRawPaidPair
import Suite.FranklV22YZEarlyDirectedFull

namespace FranklV22YZLateFastRawCached
open Real Set
open FranklV22YZIntervals FranklV22YZEarlyActualJet
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateFastDirectedCoordinate (fastA0Box)
open FranklV22YZLateFastRawPaidPair (atomRow pairRowAt)
open FranklV22YZLateFastRawAtom (atomSiteLower)
open FranklV22YZLateFastRawWeight (intersectUnit unitBox weightBox)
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

def weightFrom (q x y : Option QInterval) : QInterval :=
  match q,x,y with
  | some e,some a,some b =>
    let W := sub a b
    if 0<W.lo then intersectUnit (rdiv (sub e b) W) else unitBox
  | _,_,_=>unitBox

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

end FranklV22YZLateFastRawCached
#print axioms FranklV22YZLateFastRawCached.rawPair_eq
