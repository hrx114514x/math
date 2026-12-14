import Suite.FranklHeldOrientationChronologicalLedger
import Suite.FranklV22YZExteriorHeldOrientationFibreKLDifference

namespace FranklHeldOrientationChronologicalCharge
open scoped BigOperators
open Finset FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorHeldReference FranklV22YZExteriorHistoricalSeed
open FranklV22YZReceiptFuture FranklV22YZExteriorS4JPre FranklV22YZEndpointGibbs
open FranklHeldOrientationChronologicalLedger
noncomputable section
local notation "hc" => FranklV22YZReceiptFuture.cond
variable {A : Type*} [Fintype A]

/-- Exact chronological original-past ledger for two or three returned pairs;
the actual orientation charge is expressed using the physical high/count
correlations and the actual conditional returned-tuple correlation. -/
theorem actual_chronological_held_entropy_price {M N j : ℕ} (J : 2^j=4∨2^j=8)
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (df : (A×A)×(Fin j→A×A))
    (R : ∀ i,originalHighSitePresence p H i∈Set.Ioo (0:ℝ) 1) :
    let w := retainedSourceAndReturns p d H X j
    let U := fun z i=>retainedHighPoolBit H i z
    let o := actualSourceHighCount H ∘ Prod.fst
    let src := originalHighPairLaw p H
    let ref := highPairProductReference (originalHighSitePresence p H)
    (∑ i∈range M,hc w (historicalHighPoolAt H i) (historicalOriginalHighPrefix H i)) ≤
      hObs w U + (heldOrientationExponent (2^j)/(2^j:ℝ)) *
        (conditionalTC w (actualHighPairs H) o +
          (j:ℝ)*(KL src ref-KL (push pairCountWord src) (push pairCountWord ref))) := by
  have A := actual_chronological_held_KL_ledger J p p0 p1 d H X df (originalHighSitePresence p H) R
    (fun _=>(false,false))
  have B := actual_held_fibre_input_KL_difference p p0 p1 d H X df R
  dsimp only at A B ⊢
  rwa [B] at A

end
end FranklHeldOrientationChronologicalCharge
#print axioms FranklHeldOrientationChronologicalCharge.actual_chronological_held_entropy_price

