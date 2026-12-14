import Suite.FranklHeldOrientationHistoricalCountTCLedger
import Suite.FranklHeldOrientationHistoricalCountReference
import Suite.FranklV22YZExteriorHeldOrientationInputPriceFinal

namespace FranklHeldOrientationHistoricalCountTCLedger
open Real Set Finset FranklV22YZReceiptFuture FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorHistoricalSeed FranklV22YZExteriorActualPhysicalMarkedReceipt
open FranklV22YZExteriorHeldReference FranklV22YZExteriorS4JPre
open FranklHeldOrientationChronologicalTC FranklHeldOrientationHistoricalCountReference
open FranklV22YZEndpointGibbs
open Classical
noncomputable section

/-- The first, count-only contraction branch of bd10 (1), with the exact held
input price. This does not assert the alternative tilted-G branch. -/
theorem actual_three_returns_charged_TC_first_branch {A : Type*} [Fintype A] {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool)
    (df : (A×A)×(Fin 3→A×A))
    (rP : ∀ i,originalHighSitePresence p H i∈Ioo (0:ℝ) 1) :
    let w := retainedSourceAndReturns p d H X 3
    let U := fun z i=>retainedHighPoolBit (j:=3) H i z
    let V := actualSourceHighCount H ∘ Prod.fst
    let h := push H p
    let k := push pairCountWord (originalHighPairLaw p H)
    let C_h := (∑ i,FranklV22YZEndpointGibbs.H (push (fun z=>z i) h))-FranklV22YZEndpointGibbs.H h
    let D_K := (∑ i,FranklV22YZEndpointGibbs.H (push (fun z=>z i) k))-FranklV22YZEndpointGibbs.H k
    ((∑ i : Fin M,hObs w (fun z=>U z i))-hObs w U) ≤
      (7/8:ℝ)*D_K + (heldOrientationExponent 8/8)*
        (conditionalTC w (actualHighPairs H) V+3*(2*C_h-D_K)) := by
  have A := actual_three_returns_TC_first_branch p p0 p1 d H X df rP
  have DK := actual_retained_count_TC_is_source_DK (j:=3) p p0 p1 d H X
  have B := actual_held_weighted_TC_KL_budget (j:=3) (by decide)
    p p0 p1 d H X df (originalHighSitePresence p H) rP (fun _=>(false,false))
  have C := actual_held_fibre_input_price p p0 p1 d H X df rP
  dsimp only at A DK B C ⊢
  rw [DK] at A
  rw [C,show (2:ℕ)^3=8 by decide,show (2:ℝ)^3=8 by norm_num] at B
  exact A.trans (add_le_add_left B _)

end
end FranklHeldOrientationHistoricalCountTCLedger
#print axioms FranklHeldOrientationHistoricalCountTCLedger.actual_three_returns_charged_TC_first_branch

