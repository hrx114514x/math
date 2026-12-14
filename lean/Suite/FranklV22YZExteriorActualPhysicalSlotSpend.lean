import Suite.FranklV22YZExteriorActualPhysicalOverflowBudget

namespace FranklV22YZExteriorActualPhysicalOverflowBudget
open Finset Set FranklV22YZLateS30LiteralPrefix FranklV22YZExteriorLiteralConditionalCategory
open FranklV22YZExteriorActualMarkedFactorCharge FranklV22YZExteriorActualMarkedReferenceLaw
open FranklV22YZExteriorActualPhysicalMarkedReceipt
open FranklV22YZExteriorReturnedPoolProjection FranklV22YZExteriorActualCoarseOverflow
open FranklV22YZLateS30RawPayments (countReceiptInfo)
open scoped BigOperators
open Classical
variable {A P : Type*} [Fintype A] [Fintype P]

noncomputable def physicalDelta {M N : ℕ} (p : A→ℝ) (pre : A→P)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (d : A×A) (i : Fin N) (eps U : ℝ)
    (f : PhysicalReceipt M N × (P×P)) : ℝ :=
  if f.1.2 i ∧ markPrefix p pre (fun a=> !(X a i)) eps U f.2 then
    (∑ j,if markPrefix p pre (fun a=> !(X a i)) eps U j then
       commonMass (commonLaw (fun z=>p z.1*p z.2) (finiteReceipt H X) d f.1)
          (fun a=>(pre a.1,pre a.2)) j else 0)^2 else 0

noncomputable def physicalν {M N : ℕ} (p : A→ℝ) (pre : A→P)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (d : A×A) (i : Fin N) : ℝ :=
  let pPair : A×A→ℝ := fun z=>p z.1*p z.2
  let om := fun a=> !(X a i)
  let fine := physicalFine H X pre
  countReceiptInfo (commonMass pPair fine) (categoryLaw pPair fine d (nextPair om))
          (fun f=>categoryLaw pPair (ownUnionReceipt pre om) d (nextPair om) (physicalDown i f))

noncomputable def physicalSlotExcess {M N : ℕ} (p : A→ℝ) (pre : A→P)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (d : A×A) (i : Fin N) (eps U C : ℝ)
    (split : Bool) : ℝ :=
  let pPair : A×A→ℝ := fun z=>p z.1*p z.2
  let fine := physicalFine H X pre
  ∑ f,commonMass pPair fine f*physicalDelta p pre H X d i eps U f*
    max 0 (oneReturnEvent (commonLaw pPair fine d f)
       (physicalEvent p pre (fun a=> !(X a i)) eps U split)-C)

theorem physicalDelta_to_mark {M N : ℕ} (p : A→ℝ) (pre : A→P)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (d : A×A) (i : Fin N) (eps U : ℝ)
    (f : PhysicalReceipt M N × (P×P))
    (P0 : 0<physicalDelta p pre H X d i eps U f) :
    markRead p pre (fun a=> !(X a i)) eps U (physicalDown i f) := by
  classical
  by_cases J : f.1.2 i ∧ markPrefix p pre (fun a=> !(X a i)) eps U f.2
  · exact J
  · simp [physicalDelta,J] at P0

/-- Original cost for one high-sole or split slot; the only conditions on
the caps are the scalar menu domains. The same actual information ν pays
each slot with its exact derivative-based inverse slope. -/
theorem actual_physical_slot_excess_paid {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1)
    (pre : A→P) (H : A→Fin M→Bool) (X : A→Fin N→Bool)
    (d : A×A) (i : Fin N) (eps U C : ℝ) (split : Bool)
    (E1 : eps<1) (U1 : U<1) (C1 : C<1)
    (R0 : (1/2:ℝ)≤refCap eps U split) (R1 : refCap eps U split<C) :
    physicalSlotExcess p pre H X d i eps U C split ≤
      inverseSlope C (refCap eps U split)*physicalν p pre H X d i := by
  classical
  let w : A×A→ℝ := fun z=>p z.1*p z.2
  let om := fun a=> !(X a i)
  let fine := physicalFine H X pre
  let δ := physicalDelta p pre H X d i eps U
  let r := refCap eps U split
  let E := physicalEvent p pre om eps U split
  let G := fun (f : PhysicalReceipt M N × (P×P)) (a : A×A)=>refEvent p pre om eps U split (physicalDown i f) (nextPair om a)
  have Pay := actual_marked_factor_paid p p0 p1 pre om d fine (physicalDown i)
    (physicalDown_exact H X pre i) δ
    (fun f=>(physical_discount_unit p p0 p1 pre H X d i eps U f).1)
    (fun f=>(physical_discount_unit p p0 p1 pre H X d i eps U f).2)
    eps U C E1 U1 C1 split R0 R1 (physicalDelta_to_mark p pre H X d i eps U)
  dsimp only at Pay
  have Eq :
      physicalSlotExcess p pre H X d i eps U C split =
      ∑ f,commonMass w fine f*(δ f*max 0 (oneReturnEvent (commonLaw w fine d f) (G f)-C)) := by
    unfold physicalSlotExcess
    apply sum_congr rfl
    intro f _
    change commonMass w fine f*δ f*max 0 (oneReturnEvent (commonLaw w fine d f) E-C)=_
    rw [mul_assoc]
    by_cases FM : commonMass w fine f=0
    · simp [FM]
    by_cases D0 : δ f=0
    · simp [D0]
    have W0 (z : A×A) : 0≤w z := mul_nonneg (p0 _) (p0 _)
    have W1 : ∑ z,w z=1 := by
      change (∑ z : A×A,p z.1*p z.2)=1
      rw [Fintype.sum_prod_type]
      simp [←mul_sum,p1]
    have Mf : 0<commonMass w fine f :=
      lt_of_le_of_ne ((common_law_exact_factor w fine d W0 W1).1 f) (Ne.symm FM)
    have D : 0<δ f := lt_of_le_of_ne (physical_discount_unit p p0 p1 pre H X d i eps U f).1 (Ne.symm D0)
    have Q := physical_marked_fine_event_eq p p0 p1 pre H X i d eps U split f Mf
      (physicalDelta_to_mark p pre H X d i eps U f D)
    dsimp only at Q
    have Q' : oneReturnEvent (commonLaw w fine d f) E=oneReturnEvent (commonLaw w fine d f) (G f) := Q
    rw [Q']
  apply inverseSlope_payment R0 R1 C1
  rw [Eq]
  exact Pay

end FranklV22YZExteriorActualPhysicalOverflowBudget
#print axioms FranklV22YZExteriorActualPhysicalOverflowBudget.actual_physical_slot_excess_paid
