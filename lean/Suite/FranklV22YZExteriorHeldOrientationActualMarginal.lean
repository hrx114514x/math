import Suite.FranklV22YZExteriorHeldOrientationActualSwap
import Suite.FranklV22YZExteriorS4Sharp2Marginal

namespace FranklV22YZExteriorHeldReference
open Finset FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZExteriorActualMarkedReceiptTower FranklV22YZExteriorActualPhysicalMarkedReceipt
open FranklV22YZExteriorLiteralConditionalCategory FranklV22YZExteriorHistoricalSeed
open FranklV22YZExteriorS4S5Transport
open scoped BigOperators
open Classical
variable {A R : Type*} [Fintype A] [Fintype R]

theorem receipt_weighted_expectation (p : A→ℝ) (obs : A→R) (f : R→ℝ) :
    ∑ r,commonMass p obs r*f r=∑ a,p a*f (obs a) := by
  unfold commonMass commonJoint
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [sum_eq_single (obs z)]
  · simp
  · intro r _ E
    simp [E.symm]
  · simp

/-- Retaining the original source pair jointly with the redraws does not
change the joint law of the receipt and any single returned ordered pair. -/
theorem actual_retained_redraw_receipt_marginal {M N j : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (b : Fin j)
    (E : ((Fin M→Fin 3)×(Fin N→Bool))→A×A→Prop) :
    oneReturnEvent (retainedSourceAndReturns p d H X j) (fun z=>E (finiteReceipt H X z.1) (z.2 b)) =
      oneReturnEvent (fun a : A×A=>p a.1*p a.2) (fun z=>E (finiteReceipt H X z) z) := by
  let w : A×A→ℝ := fun z=>p z.1*p z.2
  let rc := finiteReceipt H X
  let q := commonLaw w rc d
  have w0 : ∀ z,0≤w z := fun z=>mul_nonneg (p0 z.1) (p0 z.2)
  have w1 : ∑ z,w z=1 := FranklV22YZExteriorActualMarkedMoments.om_pair_law_normalized p p1
  have F := common_law_exact_factor w rc d w0 w1
  calc
    _ = ∑ a,w a*oneReturnEvent (q (rc a)) (E (rc a)) := by
      unfold oneReturnEvent
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro a _
      have M := actual_iid_return_slot_event (q (rc a)) (F.2.2.2.1 (rc a)) b (E (rc a))
      unfold oneReturnEvent at M
      rw [←M,mul_sum]
      apply sum_congr rfl
      intro z _
      by_cases B : E (rc a) (z b) <;> simp [B,retainedSourceAndReturns,q,rc,w]
    _ = ∑ r,commonMass w rc r*oneReturnEvent (q r) (E r) :=
      (receipt_weighted_expectation w rc (fun r=>oneReturnEvent (q r) (E r))).symm
    _ = _ := by
      have M (r) : commonMass w rc r*oneReturnEvent (q r) (E r)=
          ∑ a,if E r a then commonJoint w rc r a else 0 := by
        unfold oneReturnEvent
        rw [mul_sum]
        apply sum_congr rfl
        intro a _
        by_cases Z : E r a
        · simp only [Z,if_true]
          exact F.2.2.2.2.1 r a
        · simp [Z]
      simp_rw [M]
      unfold oneReturnEvent
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_eq_single (rc a)]
      · by_cases B : E (rc a) a <;> simp [B,commonJoint,rc,w]
      · intro r _ B
        simp [commonJoint,B.symm]
      · simp

end FranklV22YZExteriorHeldReference
#print axioms FranklV22YZExteriorHeldReference.actual_retained_redraw_receipt_marginal
