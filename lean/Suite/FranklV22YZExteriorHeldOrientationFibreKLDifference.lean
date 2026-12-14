import Suite.FranklV22YZExteriorHeldOrientationInputPriceIdentity
import Suite.FranklV22YZExteriorHeldOrientationPhysicalInputKLBudget
import Suite.FranklV22YZExteriorHeldOrientationUnrestricted

namespace FranklV22YZExteriorHeldReference
open Finset FranklV22YZLateS30LiteralPrefix FranklV22YZEndpointGibbs
open FranklV22YZExteriorLiteralConditionalCategory FranklV22YZExteriorHistoricalSeed
open FranklV22YZExteriorReturnedPoolProjection FranklV22YZExteriorActualMarkedReceiptTower
open FranklV22YZExteriorS4JPre FranklV22YZReceiptFuture
open scoped BigOperators
open Classical
variable {A : Type*} [Fintype A]

theorem actual_held_fibre_input_KL_difference {M N j : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (df : (A×A)×(Fin j→A×A))
    (P : ∀ i,originalHighSitePresence p H i∈Set.Ioo (0:ℝ) 1) :
    let w := retainedSourceAndReturns p d H X j
    let o := actualSourceHighCount H ∘ Prod.fst
    let b := actualHighPairs (j:=j) H
    let src := originalHighPairLaw p H
    let ref := highPairProductReference (originalHighSitePresence p H)
    (∑ v,commonMass w o v*KL (actualHeldHighLaw p d H X v df)
        (heldReturnReference j (originalHighSitePresence p H) v (fun _=>(false,false))))=
      conditionalTC w b o+(j:ℝ)*(KL src ref-KL (push pairCountWord src) (push pairCountWord ref)) := by
  dsimp only
  let w := retainedSourceAndReturns p d H X j
  let o := actualSourceHighCount H ∘ (Prod.fst : (A×A)×(Fin j→A×A)→A×A)
  let r := originalHighSitePresence p H
  let dRef : Fin M→Bool×Bool := fun _=>(false,false)
  have W := retained_original_and_returns_normalized p p0 p1 d H X j
  have E (v) : commonMass w o v*KL (actualHeldHighLaw p d H X v df) (heldReturnReference j r v dRef) =
      commonMass w o v*KL (categoryLaw w o df (actualHighPairs H) v)
        (fun z=>∏ i,commonLaw (highPairProductReference r) pairCountWord dRef v (z i)) := by
    rcases eq_or_lt_of_le ((common_law_exact_factor w o df W.1 W.2).1 v) with Z|Z
    · simp only [←Z,zero_mul]
    · exact congrArg (fun k=>commonMass w o v*k) (actual_held_high_KL_unrestricted p p0 p1 d H X v df Z r P dRef)
  calc
    _ = ∑ v,commonMass w o v*KL (categoryLaw w o df (actualHighPairs H) v)
        (fun z=>∏ i,commonLaw (highPairProductReference r) pairCountWord dRef v (z i)) :=
      sum_congr rfl (fun v _=>E v)
    _ = _ := actual_original_held_return_input_KL p p0 p1 d H X df r P

end FranklV22YZExteriorHeldReference
#print axioms FranklV22YZExteriorHeldReference.actual_held_fibre_input_KL_difference

