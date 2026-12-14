import Suite.FranklHeldOrientationHistoricalCountTCLedgerTwo
import Suite.FranklHeldOrientationHistoricalCountReference
import Suite.FranklV22YZExteriorHeldOrientationInputPriceFinal

namespace FranklHeldOrientationHistoricalCountTCLedgerTwo
open Real Set Finset FranklV22YZReceiptFuture FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorHistoricalSeed FranklV22YZExteriorActualPhysicalMarkedReceipt
open FranklV22YZExteriorHeldReference FranklV22YZExteriorS4JPre
open FranklHeldOrientationChronologicalTC FranklHeldOrientationHistoricalCountReference
open FranklV22YZEndpointGibbs
open Classical
noncomputable section

/-- The first, count-only contraction branch of bd10 (1), with the exact held
input price. This does not assert the alternative tilted-G branch. -/
theorem actual_two_returns_charged_TC_first_branch {A : Type*} [Fintype A] {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool)
    (df : (A×A)×(Fin 2→A×A))
    (rP : ∀ i,originalHighSitePresence p H i∈Ioo (0:ℝ) 1) :
    let w := retainedSourceAndReturns p d H X 2
    let U := fun z i=>retainedHighPoolBit (j:=2) H i z
    let V := actualSourceHighCount H ∘ Prod.fst
    let h := push H p
    let k := push pairCountWord (originalHighPairLaw p H)
    let C_h := (∑ i,FranklV22YZEndpointGibbs.H (push (fun z=>z i) h))-FranklV22YZEndpointGibbs.H h
    let D_K := (∑ i,FranklV22YZEndpointGibbs.H (push (fun z=>z i) k))-FranklV22YZEndpointGibbs.H k
    ((∑ i : Fin M,hObs w (fun z=>U z i))-hObs w U) ≤
      (3/4:ℝ)*D_K + (heldOrientationExponent 4/4)*
        (conditionalTC w (actualHighPairs H) V+2*(2*C_h-D_K)) := by
  have A := actual_two_returns_TC_first_branch p p0 p1 d H X df rP
  have DK := actual_retained_count_TC_is_source_DK (j:=2) p p0 p1 d H X
  have B := actual_held_weighted_TC_KL_budget (j:=2) (by decide)
    p p0 p1 d H X df (originalHighSitePresence p H) rP (fun _=>(false,false))
  have C := actual_held_fibre_input_price p p0 p1 d H X df rP
  dsimp only at A DK B C ⊢
  rw [DK] at A
  rw [C,show (2:ℕ)^2=4 by decide,show (2:ℝ)^2=4 by norm_num] at B
  exact A.trans (add_le_add_left B _)

end
end FranklHeldOrientationHistoricalCountTCLedgerTwo
#print axioms FranklHeldOrientationHistoricalCountTCLedgerTwo.actual_two_returns_charged_TC_first_branch

