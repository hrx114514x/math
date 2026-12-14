import Suite.FranklV22YZLateAllowance136HighEdgeJoin
namespace FranklV22YZLateS30SmallTopANumerics
open FranklV22YZIntervals FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateAllowance136ActualCompact FranklV22YZLateAllowance136OriginalSingletons
open FranklV22YZLateAllowance136HighEdgeNumerics (highDerivativeCover highEdge)
open FranklV22YZLateAllowance136HighEndpointCover (endpointBand)
open FranklV22YZLateAtomBox (A0Box)
def xTop : QInterval := ⟨0.1175,0.135⟩
def highDerivativeBandOn (r : Row) (Q X : QInterval) (n : ℕ) : Bool :=
  match rowIntervals r,A0Box Q with
  | some B,some E => highDerivativeCover r B E highEdge n X
  | _,_=>false
set_option maxRecDepth 12000 in
theorem decreasing_witness : highDerivativeBandOn profileA qBandA xTop 12=true := by native_decide
set_option maxRecDepth 12000 in
theorem endpoint_one_witness : endpointBand profileA qBandA xTop 0 12=true := by native_decide
end FranklV22YZLateS30SmallTopANumerics
#print axioms FranklV22YZLateS30SmallTopANumerics.decreasing_witness
#print axioms FranklV22YZLateS30SmallTopANumerics.endpoint_one_witness

