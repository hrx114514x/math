import Suite.FranklV22YZExteriorS4JPreAllocationPhysical
import Suite.FranklV22YZExteriorS4ConditionalTC
import Suite.FranklV22YZExteriorActualMarkedReferenceLaw

namespace FranklV22YZExteriorS4IStar
open Finset FranklV22YZReceiptFuture FranklV22YZEndpointGibbs FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorActualReturnExchangeability FranklV22YZExteriorActualPhysicalMarkedReceipt
open FranklV22YZExteriorS4JPre FranklV22YZExteriorS4ConditionalInfo
open FranklV22YZExteriorLiteralConditionalCategory
open FranklV22YZExteriorReturnedPoolProjection
open FranklV22YZExteriorActualMarkedReferenceLaw (actual_event_law_quotient)
open scoped BigOperators
open Classical
variable {A P : Type*} [Fintype A] [Fintype P] [DecidableEq P]

abbrev TripleReceipt (A : Type*) (M N : ℕ) :=
  ((Fin M→Fin 3) × (Fin N→Bool)) × (Fin 3→A×A)

theorem explicit_compatible_event_projection {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (E : TripleReceipt A M N→Prop) :
    oneReturnEvent (supportedReturnWeight p d H X) (fun z=>E z.val) =
      oneReturnEvent (originalJointTriple (fun z : A×A=>p z.1*p z.2) (finiteReceipt H X) d) E := by
  classical
  let q : A×A→ℝ := fun a=>p a.1*p a.2
  let r := finiteReceipt H X
  let w := originalJointTriple q r d
  have Q0 (a : A×A) : 0≤q a := mul_nonneg (p0 a.1) (p0 a.2)
  have Q1 : ∑ a,q a=1 := FranklV22YZExteriorActualMarkedMoments.om_pair_law_normalized p p1
  have F := common_law_exact_factor q r d Q0 Q1
  unfold oneReturnEvent
  change (∑ z : CompatibleReturns H X,if E z.val then w z.val else 0)=∑ z,if E z then w z else 0
  calc
    _ = ∑ z ∈ univ.filter (fun z : TripleReceipt A M N=>∀ j,r (z.2 j)=z.1),if E z then w z else 0 := by
      rw [Finset.sum_subtype (p:=fun z : TripleReceipt A M N=>∀ j,finiteReceipt H X (z.2 j)=z.1)
        _ (fun _=>by simp [r])]
    _ = _ := by
      apply sum_subset (filter_subset _ _)
      intro z _ hz
      have V : ¬∀ j,r (z.2 j)=z.1 := by simpa using hz
      obtain ⟨j,W⟩ := not_forall.mp V
      have Z : w z=0 := by
        unfold w originalJointTriple
        rcases eq_or_lt_of_le (F.1 z.1) with Q|Q
        · rw [←Q,zero_mul]
        · have QZ : commonLaw q r d z.1 (z.2 j)=0 := by simp [commonLaw,commonJoint,Q.ne',W]
          rw [prod_eq_zero (mem_univ j) QZ,mul_zero]
      simp [Z]

theorem originalJointTriple_receipt_rectangle {M N : ℕ}
    (p : A→ℝ) (d : A×A) (H : A→Fin M→Bool) (X : A→Fin N→Bool)
    (r : (Fin M→Fin 3) × (Fin N→Bool)) (E : Fin 3→A×A→Prop) :
    oneReturnEvent (originalJointTriple (fun z : A×A=>p z.1*p z.2) (finiteReceipt H X) d)
        (fun z=>z.1=r ∧ ∀ j,E j (z.2 j)) =
      commonMass (fun z : A×A=>p z.1*p z.2) (finiteReceipt H X) r *
        returnRectangle (commonLaw (fun z : A×A=>p z.1*p z.2) (finiteReceipt H X) d r) E := by
  classical
  unfold oneReturnEvent
  rw [Fintype.sum_prod_type,sum_eq_single r]
  · unfold returnRectangle originalJointTriple
    rw [mul_sum]
    apply sum_congr rfl
    intro z _
    by_cases V : ∀ j,E j (z j) <;> simp [V]
  · intro s _ V
    exact sum_eq_zero (fun _ _=>by simp [V])
  · simp

theorem actual_terminal_conditional_independence {M N : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (f : A×A→P) (deflt : CompatibleReturns H X)
    (r : (Fin M→Fin 3) × (Fin N→Bool))
    (Pos : 0<commonMass (supportedReturnWeight p d H X) (fun z=>z.val.1) r) :
    let obs := fun z : CompatibleReturns H X=>z.val.1
    let pPair := fun z : A×A=>p z.1*p z.2
    let w := supportedReturnWeight p d H X
    let q := commonLaw pPair (finiteReceipt H X) d r
    let a := fun (z : CompatibleReturns H X) j=>f (z.val.2 j)
    categoryLaw w obs deflt a r = fun v : Fin 3→P => ∏ j,oneReturnEvent q (fun z=>f z=v j) := by
  classical
  dsimp only
  let pp := fun z : A×A=>p z.1*p z.2
  let w := supportedReturnWeight p d H X
  let obs := fun z : CompatibleReturns H X=>z.val.1
  let q := commonLaw pp (finiteReceipt H X) d r
  have F := common_law_exact_factor pp (finiteReceipt H X) d
    (fun z=>mul_nonneg (p0 z.1) (p0 z.2))
    (FranklV22YZExteriorActualMarkedMoments.om_pair_law_normalized p p1)
  have M : commonMass w obs r=commonMass pp (finiteReceipt H X) r := by
    trans oneReturnEvent w (fun z=>z.val.1=r)
    · unfold oneReturnEvent commonMass commonJoint
      apply sum_congr rfl
      intro z _
      by_cases W : obs z=r <;> simpa [obs] using W
    rw [explicit_compatible_event_projection p p0 p1 d H X (fun z=>z.1=r)]
    have J := originalJointTriple_receipt_rectangle p d H X r (fun _ _=>True)
    simp only [forall_const,and_true] at J
    rw [J,return_rectangle_factor]
    simp [oneReturnEvent,←show pp=(fun z : A×A=>p z.1*p z.2) from rfl,F.2.2.2.1 r]
  funext v
  unfold categoryLaw
  rw [actual_event_law_quotient _ obs deflt r Pos]
  have EQ (z : CompatibleReturns H X) :
      (fun j=>f (z.val.2 j))=v ↔ ∀ j,f (z.val.2 j)=v j :=
    ⟨fun G j=>congrFun G j,funext⟩
  simp_rw [EQ]
  rw [explicit_compatible_event_projection p p0 p1 d H X (fun z=>z.1=r ∧ ∀ j,f (z.2 j)=v j)]
  rw [originalJointTriple_receipt_rectangle p d H X r (fun j z=>f z=v j),M]
  rw [mul_comm, mul_div_cancel_right₀ _ (M ▸ Pos).ne',return_rectangle_factor]

end FranklV22YZExteriorS4IStar
#print axioms FranklV22YZExteriorS4IStar.actual_terminal_conditional_independence
