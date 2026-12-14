import Suite.FranklV22YZLateFirstOuterAltCompact

namespace FranklV22YZLateFirstOuterAllActual1D
open Real Set Finset
open scoped BigOperators
open FranklV22YZIntervals
open FranklV22YZEarlyTangent (A0)
open FranklV22YZEarlyRawTransfer (sourceΓ)
open FranklV22YZLateOuterNumerator (physicalOffset)
open FranklV22YZLateTwoRootPrice (twoBranch)
open FranklV22YZLateAtomBox (A0Box)
open FranklV22YZLateFirstOuterConfig
open FranklV22YZLateFirstOuterAlternate
open FranklV22YZLateFirstOuterAltCompact
open FranklV22YZLateFirstOuterCompact (firstQL)

def rates : QInterval := ⟨1/512,1⟩

def qRoofCoordinateCheck : Bool :=
  match A0Box (point 0.62675) with
  | none=>false
  | some A=>decide ((1.05:ℚ)≤A.lo)

end FranklV22YZLateFirstOuterAllActual1D
namespace FranklV22YZLateFirstOuterAllActual1D
open FranklV22YZLateFirstOuterAltCompact
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem exact_full_rate_affine_compact_check : altCover 13 rates=true := by native_decide
theorem qRoofCoordinate_numeric : qRoofCoordinateCheck=true := by native_decide
#print axioms exact_full_rate_affine_compact_check
#print axioms qRoofCoordinate_numeric
end FranklV22YZLateFirstOuterAllActual1D
