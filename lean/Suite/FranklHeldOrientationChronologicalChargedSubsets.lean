import Suite.FranklHeldOrientationChronologicalLedger
import Suite.FranklV22YZExteriorHeldOrientationInputPriceFinal
import Suite.FranklHeldOrientationSubsetTC

namespace FranklHeldOrientationChronologicalChargedSubsets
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
theorem actual_chronological_held_total_correlation_price {M N j : ℕ} (J : 2^j=4∨2^j=8)
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (df : (A×A)×(Fin j→A×A))
    (R : ∀ i,originalHighSitePresence p H i∈Set.Ioo (0:ℝ) 1) :
    let w := retainedSourceAndReturns p d H X j
    let U := fun z i=>retainedHighPoolBit H i z
    let o := actualSourceHighCount H ∘ Prod.fst
    let src := originalHighPairLaw p H
    let h := push H p
    let k := push pairCountWord src
    let C_h := (∑ i,FranklV22YZEndpointGibbs.H (push (fun z=>z i) h))-FranklV22YZEndpointGibbs.H h
    let D_K := (∑ i,FranklV22YZEndpointGibbs.H (push (fun z=>z i) k))-FranklV22YZEndpointGibbs.H k
    (∑ i∈range M,hc w (historicalHighPoolAt H i) (historicalOriginalHighPrefix H i)) ≤
      hObs w U + (heldOrientationExponent (2^j)/(2^j:ℝ)) *
        (conditionalTC w (actualHighPairs H) o + (j:ℝ)*(2*C_h-D_K)) := by
  have A := actual_chronological_held_KL_ledger J p p0 p1 d H X df (originalHighSitePresence p H) R
    (fun _=>(false,false))
  have B := actual_held_fibre_input_price p p0 p1 d H X df R
  dsimp only at A B ⊢
  rwa [B] at A


theorem actual_held_all_subsets_total_correlation_budget {M N j : ℕ} (J : 2^j=4∨2^j=8)
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (df : (A×A)×(Fin j→A×A))
    (R : ∀ i,originalHighSitePresence p H i∈Set.Ioo (0:ℝ) 1) (s : Finset (Fin M)) :
    let w := retainedSourceAndReturns p d H X j
    let U := fun z i=>retainedHighPoolBit H i z
    let o := actualSourceHighCount H ∘ Prod.fst
    let src := originalHighPairLaw p H
    let h := push H p
    let k := push pairCountWord src
    let C_h := (∑ i,FranklV22YZEndpointGibbs.H (push (fun z=>z i) h))-FranklV22YZEndpointGibbs.H h
    let D_K := (∑ i,FranklV22YZEndpointGibbs.H (push (fun z=>z i) k))-FranklV22YZEndpointGibbs.H k
    conditionalTC w (fun z (i : {i // i∈s})=>U z i.val) o ≤ (heldOrientationExponent (2^j)/(2^j:ℝ)) *
        (conditionalTC w (actualHighPairs H) o + (j:ℝ)*(2*C_h-D_K)) := by
  have P := retained_original_and_returns_normalized p p0 p1 d H X j
  have S := FranklHeldOrientationSubsetTC.conditionalTC_restrict_le _ P.1 P.2
    (fun z i=>retainedHighPoolBit (j:=j) H i z) (actualSourceHighCount H ∘ Prod.fst) df s
  have U := FranklHeldOrientationChronologicalTC.actual_held_weighted_TC_KL_budget J
    p p0 p1 d H X df (originalHighSitePresence p H) R (fun _=>(false,false))
  have B := actual_held_fibre_input_price p p0 p1 d H X df R
  dsimp only at U B ⊢
  rw [B] at U
  exact S.trans U

end
end FranklHeldOrientationChronologicalChargedSubsets
#print axioms FranklHeldOrientationChronologicalChargedSubsets.actual_chronological_held_total_correlation_price
#print axioms FranklHeldOrientationChronologicalChargedSubsets.actual_held_all_subsets_total_correlation_budget

