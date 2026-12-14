import Suite.FranklV22YZLateAllowance136HighEdgeJoin
namespace FranklV22YZLateS30SmallTopBNumerics
open FranklV22YZIntervals FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateAllowance136ActualCompact FranklV22YZLateAllowance136OriginalSingletons
open FranklV22YZLateAllowance136HighEdgeNumerics (highDerivativeCover highEdge)
open FranklV22YZLateAllowance136HighEndpointCover (endpointBand)
open FranklV22YZLateAtomBox (A0Box)
def xTop : QInterval := ⟨0.10,0.135⟩
def highDerivativeBandOn (r : Row) (Q X : QInterval) (n : ℕ) : Bool :=
  match rowIntervals r,A0Box Q with
  | some B,some E => highDerivativeCover r B E highEdge n X
  | _,_=>false
set_option maxRecDepth 12000 in
theorem decreasing_witness : highDerivativeBandOn profileB qBandB xTop 12=true := by native_decide
set_option maxRecDepth 12000 in
theorem endpoint_one_witness : endpointBand profileB qBandB xTop 0 12=true := by native_decide
end FranklV22YZLateS30SmallTopBNumerics
#print axioms FranklV22YZLateS30SmallTopBNumerics.decreasing_witness
#print axioms FranklV22YZLateS30SmallTopBNumerics.endpoint_one_witness

