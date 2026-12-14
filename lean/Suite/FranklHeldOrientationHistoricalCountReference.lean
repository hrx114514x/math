import Suite.FranklV22YZExteriorHeldOrientationInputPriceFinal
import Suite.FranklV22YZExteriorHistoricalPhysicalSeedChain

namespace FranklHeldOrientationHistoricalCountReference
open Finset FranklV22YZEndpointGibbs FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorActualPhysicalMarkedReceipt FranklV22YZExteriorHistoricalSeed
open FranklV22YZExteriorHeldReference FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZReceiptFuture
open Classical
noncomputable section

universe u v

theorem source_observable_push {A : Type u} {B : Type v} [Fintype A] [Fintype B] [DecidableEq B]
    {M N j : ℕ} (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (f : A×A→B) :
    push (f ∘ Prod.fst) (retainedSourceAndReturns p d H X j) =
      push f (fun a=>p a.1*p a.2) := by
  funext b
  have J {T : Type u} [Fintype T] (q : T→ℝ) (g : T→B) :
      push g q b=oneReturnEvent q (fun z=>g z=b) := by
    unfold push oneReturnEvent
    rw [sum_filter]
    apply sum_congr rfl
    intro z _
    by_cases D : g z=b <;> simp [D]
  rw [J,J]
  exact actual_retained_original_pair_marginal p p0 p1 d H X j (fun a=>f a=b)

theorem actual_retained_full_count_law {A : Type*} [Fintype A] {M N j : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) :
    push (actualSourceHighCount H ∘ Prod.fst) (retainedSourceAndReturns p d H X j) =
      push pairCountWord (originalHighPairLaw p H) := by
  rw [source_observable_push p p0 p1 d H X (actualSourceHighCount H)]
  unfold originalHighPairLaw
  rw [push_comp]
  rfl

theorem actual_retained_count_TC_is_source_DK {A : Type*} [Fintype A] {M N j : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) :
    let w := retainedSourceAndReturns p d H X j
    let V := actualSourceHighCount H ∘ Prod.fst
    let k := push pairCountWord (originalHighPairLaw p H)
    ((∑ i : Fin M,hObs w (fun z=>V z i))-hObs w V) =
      (∑ i : Fin M,FranklV22YZEndpointGibbs.H (push (fun z=>z i) k))-
        FranklV22YZEndpointGibbs.H k := by
  dsimp only
  let w := retainedSourceAndReturns p d H X j
  let V := actualSourceHighCount H ∘ (Prod.fst : (A×A)×(Fin j→A×A)→A×A)
  let k := push pairCountWord (originalHighPairLaw p H)
  have L : push V w=k := actual_retained_full_count_law p p0 p1 d H X
  have Li (i : Fin M) : push (fun z=>V z i) w=push (fun z=>z i) k := by
    rw [←L,push_comp]
    rfl
  change ((∑ i : Fin M,FranklV22YZEndpointGibbs.H (push (fun z=>V z i) w))-
      FranklV22YZEndpointGibbs.H (push V w))=_
  simp_rw [Li,L]
  rfl

end
end FranklHeldOrientationHistoricalCountReference
#print axioms FranklHeldOrientationHistoricalCountReference.actual_retained_full_count_law
#print axioms FranklHeldOrientationHistoricalCountReference.actual_retained_count_TC_is_source_DK

