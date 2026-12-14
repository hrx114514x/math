import Suite.FranklV22YZExteriorS4S5Transport

namespace FranklV22YZExteriorS4S5Transport
open Finset Real FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorReturnedPoolProjection FranklV22YZExteriorActualMarkedReceiptTower
open FranklV22YZExteriorLiteralConditionalCategory FranklV22YZEndpointGibbs FranklV22YZEndpointSharpActual
open FranklV22YZExteriorS4JPre FranklV22YZExteriorS4IStar
open FranklV22YZExteriorS5ActualOrientationMix FranklV22YZExteriorActualPhysicalMarkedReceipt
open scoped BigOperators
open Classical
variable {A : Type*} [Fintype A]

theorem actual_fine_Psi_same_projected_law {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (d0 : CompatibleReturns H X)
    (i : Fin N) (b : Fin 3) :
    let q : A×A→ℝ := fun a=>p a.1*p a.2
    let w := originalReturnedLaw (n:=3) q (finiteReceipt H X) d
    let hist := fun a : A×A=>(armPrefix H X i.val a.1,armPrefix H X i.val a.2)
    (∑ h,commonMass (supportedReturnWeight p d H X) (returnedPrefixes H X i.val) h*
      rawPsi (categoryLaw (supportedReturnWeight p d H X) (returnedPrefixes H X i.val) d0
        (fun z=>pairAt H X i.val z b) h)) =
    ∑ h,commonMass w (seenHistory hist) h*rawPsi
      (push (fun z=>(X (z.2 b).1 i,X (z.2 b).2 i)) (commonLaw w (seenHistory hist) d0.val h)) := by
  dsimp only
  let q : A×A→ℝ := fun a=>p a.1*p a.2
  let w := originalReturnedLaw (n:=3) q (finiteReceipt H X) d
  let hist := fun a : A×A=>(armPrefix H X i.val a.1,armPrefix H X i.val a.2)
  let S := fun z : ((Fin M→Fin 3)×(Fin N→Bool))×(Fin 3→A×A)=>
    ∀ j,finiteReceipt H X (z.2 j)=z.1
  have Q0 : ∀ a,0≤q a := fun a=>mul_nonneg (p0 a.1) (p0 a.2)
  have Q1 : ∑ a,q a=1 := FranklV22YZExteriorActualMarkedMoments.om_pair_law_normalized p p1
  have W := originalReturnedLaw_normalized (n:=3) q Q0 Q1 (finiteReceipt H X) d
  have Z (z) (N : ¬S z) : w z=0 := by
    rcases eq_or_lt_of_le (W.1 z) with V|V
    · exact V.symm
    · exact (N (fun j=>positive_return_receipt_compatible q Q0 Q1 (finiteReceipt H X) d z V j)).elim
  have P : (fun z : CompatibleReturns H X=>pairAt H X i.val z b) =
      (fun z : CompatibleReturns H X=>(X (z.val.2 b).1 i,X (z.val.2 b).2 i)) := by
    funext z
    simp [pairAt,i.isLt]
  rw [P]
  apply sum_congr rfl
  intro h _
  change commonMass (fun z : Subtype S=>w z.val) (fun z=>seenHistory hist z.val) h *
      rawPsi (categoryLaw (fun z : Subtype S=>w z.val) (fun z=>seenHistory hist z.val) d0
        (fun z=>(X (z.val.2 b).1 i,X (z.val.2 b).2 i)) h) =
    commonMass w (seenHistory hist) h*rawPsi
      (push (fun z=>(X (z.2 b).1 i,X (z.2 b).2 i)) (commonLaw w (seenHistory hist) d0.val h))
  rw [actual_restrict_mass S w Z]
  by_cases M0 : commonMass w (seenHistory hist) h=0
  · simp [M0]
  · rw [actual_restrict_posterior_category S w Z (seenHistory hist) h M0 d0
      (fun z=>(X (z.2 b).1 i,X (z.2 b).2 i))]
    congr 2
    funext x
    unfold push
    rw [sum_filter,sum_filter]
    apply sum_congr rfl
    intro z _
    by_cases hz : (X (z.2 b).1 i,X (z.2 b).2 i)=x <;> simp [hz]

end FranklV22YZExteriorS4S5Transport
#print axioms FranklV22YZExteriorS4S5Transport.actual_fine_Psi_same_projected_law
