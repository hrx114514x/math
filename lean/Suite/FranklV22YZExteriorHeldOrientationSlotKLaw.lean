import Suite.FranklV22YZExteriorHeldOrientationActualLaw

namespace FranklV22YZExteriorHeldReference
open Finset FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZExteriorActualMarkedReceiptTower FranklV22YZExteriorLiteralConditionalCategory
open FranklV22YZExteriorHistoricalSeed FranklV22YZExteriorActualPhysicalMarkedReceipt
open scoped BigOperators
open Classical
variable {Ω R B A : Type*} [Fintype Ω] [Fintype R] [Fintype A]

theorem category_weighted_joint_atom (w : Ω→ℝ) (w0 : ∀ z,0≤w z) (w1 : ∑ z,w z=1)
    (o : Ω→R) (d : Ω) (b : Ω→B) (r : R) (x : B) :
    commonMass w o r*categoryLaw w o d b r x =
      oneReturnEvent w (fun z=>o z=r ∧ b z=x) := by
  unfold categoryLaw oneReturnEvent
  rw [mul_sum]
  apply sum_congr rfl
  intro z M
  by_cases V : b z=x
  · rw [if_pos V,(common_law_exact_factor w o d w0 w1).2.2.2.2.1]
    simp [commonJoint,V]
  · simp [V]

theorem actual_held_slot_weighted_marginal {M N j : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool)
    (s : Fin j) (v : Fin M→Fin 3) (deflt : (A×A)×(Fin j→A×A)) (b : Fin M→Bool×Bool) :
    let w := retainedSourceAndReturns p d H X j
    let o := actualSourceHighCount H ∘ Prod.fst
    let pp : A×A→ℝ := fun a=>p a.1*p a.2
    commonMass w o v*categoryLaw w o deflt (fun z=>actualHighPairs H z s) v b =
      commonMass pp (actualSourceHighCount H) v*
        categoryLaw pp (actualSourceHighCount H) d (fun a i=>(H a.1 i,H a.2 i)) v b := by
  dsimp only
  let w := retainedSourceAndReturns p d H X j
  let o := actualSourceHighCount H ∘ (Prod.fst : (A×A)×(Fin j→A×A)→A×A)
  let pp : A×A→ℝ := fun a=>p a.1*p a.2
  have W := retained_original_and_returns_normalized p p0 p1 d H X j
  have P0 : ∀ a,0≤pp a := fun a=>mul_nonneg (p0 a.1) (p0 a.2)
  have P1 := FranklV22YZExteriorActualMarkedMoments.om_pair_law_normalized p p1
  rw [category_weighted_joint_atom w W.1 W.2 o,category_weighted_joint_atom pp P0 P1]
  exact actual_retained_redraw_receipt_marginal p p0 p1 d H X s
    (fun r a=>r.1=v ∧ (fun i=>(H a.1 i,H a.2 i))=b)

end FranklV22YZExteriorHeldReference
#print axioms FranklV22YZExteriorHeldReference.actual_held_slot_weighted_marginal
