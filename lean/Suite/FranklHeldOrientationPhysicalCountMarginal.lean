import Suite.FranklHeldOrientationBinomialTiltEightPhysical
import Suite.FranklV22YZExteriorHeldOrientationInputPriceFinal

namespace FranklHeldOrientationPhysicalCountMarginal
open Finset FranklV22YZEndpointGibbs FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorActualPhysicalMarkedReceipt FranklV22YZExteriorHistoricalSeed
open FranklV22YZExteriorLiteralConditionalCategory FranklV22YZExteriorHeldReference FranklV22YZExteriorReturnedPoolProjection
open FranklHeldOrientationBinomialTiltEight
open Classical
noncomputable section

theorem unit_category_is_push {Ω K : Type*} [Fintype Ω] [Fintype K] [DecidableEq K]
    (w : Ω→ℝ) (w1 : ∑ z,w z=1) (df : Ω) (g : Ω→K) (k : K) :
    categoryLaw w (fun _=>()) df g () k=push g w k := by
  have U : commonMass w (fun _=>()) ()=1 := by simpa [commonMass,commonJoint] using w1
  unfold categoryLaw oneReturnEvent push
  rw [sum_filter]
  apply sum_congr rfl
  intro z _
  simp [commonLaw,U,commonJoint]

theorem actual_retained_site_count_binomial {A : Type*} [Fintype A] {M N j : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (i : Fin M)
    (df : (A×A)×(Fin j→A×A)) (k : Fin 3) :
    let w := retainedSourceAndReturns p d H X j
    let c := (fun a : A×A=>countBit (H a.1 i) (H a.2 i)) ∘ Prod.fst
    categoryLaw w (fun _=>()) df c () k = seedQ (originalHighSitePresence p H i) k := by
  classical
  dsimp only
  let w := retainedSourceAndReturns p d H X j
  let v := fun a : A×A=>p a.1*p a.2
  let c (a : A×A) := countBit (H a.1 i) (H a.2 i)
  let g (a : A×A) := (H a.1 i,H a.2 i)
  let cb (y : Bool×Bool) := countBit y.1 y.2
  let r := originalHighSitePresence p H i
  have W := retained_original_and_returns_normalized p p0 p1 d H X j
  rw [unit_category_is_push w W.2]
  have V : push (c ∘ Prod.fst) w k=push c v k := by
    unfold push
    simp only [sum_filter]
    have T := actual_retained_original_pair_marginal p p0 p1 d H X j (fun a=>c a=k)
    unfold oneReturnEvent at T
    convert T using 1 <;> apply sum_congr rfl <;> intro z _ <;>
      by_cases B : c (by first | exact z.1 | exact z)=k <;> simp [B,Function.comp_def,w,v]
  have Src : push g v=FranklV22YZEndpointSharpActual.Q (1-r) (1-r) := by
    trans (fun y : Bool×Bool=>push (fun a=>H a i) p y.1 * push (fun a=>H a i) p y.2)
    · exact push_independent_pairD (fun a=>H a i) p
    funext y
    have F (b : Bool) : push (fun a=>H a i) p b = FranklV22YZEndpointBB.om (1-r) b := by
      have T := (push_total (fun a=>H a i) p).trans p1
      rw [Fintype.sum_bool] at T
      cases b
      · change push (fun a=>H a i) p false=1-push (fun a=>H a i) p true
        linarith
      · simp [r,originalHighSitePresence,FranklV22YZEndpointBB.om]
    rw [F,F]
    rfl
  change push (c ∘ Prod.fst) w k=_
  rw [V,show c=cb ∘ g by rfl,←push_comp,Src]
  exact actual_independent_high_pair_count r k

end
end FranklHeldOrientationPhysicalCountMarginal
#print axioms FranklHeldOrientationPhysicalCountMarginal.actual_retained_site_count_binomial

