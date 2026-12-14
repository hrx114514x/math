import Suite.FranklV22YZExteriorActualMarkedSingleReturn
import Suite.FranklV22YZExteriorPosting

namespace FranklV22YZExteriorActualMarkedReferenceLaw
open Finset FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorReturnedPoolProjection (oneReturnEvent)
open FranklV22YZExteriorActualMarkedSingleReturn (event_prod event_disjoint_add)
open FranklV22YZExteriorPosting (splitGivenUnion)
open scoped BigOperators
open Classical
variable {A P : Type*} [Fintype A] [Fintype P]

def ownUnionReceipt (pre : A→P) (om : A→Bool) (z : A×A) : P×P×Bool :=
  (pre z.1,pre z.2, !(om z.1 && om z.2))

theorem actual_event_law_quotient {S C : Type*} [Fintype S]
    (p : S→ℝ) (rc : S→C) (d : S) (c : C) (H : 0<commonMass p rc c)
    (E : S→Prop) :
    oneReturnEvent (commonLaw p rc d c) E =
       oneReturnEvent p (fun z=>rc z=c ∧ E z)/commonMass p rc c := by
  classical
  unfold oneReturnEvent
  rw [sum_div]
  apply sum_congr rfl
  intro z _
  by_cases F : rc z=c <;> by_cases G : E z <;> simp [commonLaw,commonJoint,H.ne',F,G]

/-- At a true marked own-predecessor cell, the reference is the original
iid next-pair distribution conditioned on the true union bit. No common
receipt refinement is incorrectly included in this reference. -/
theorem actual_original_own_union_reference (p : A→ℝ) (p0 : ∀ a,0≤p a)
    (pre : A→P) (om : A→Bool) (d : A×A) (l r : P)
    (M : 0<commonMass (fun z=>p z.1*p z.2) (ownUnionReceipt pre om) (l,r,true)) :
    let x := forecast p pre om l
    let y := forecast p pre om r
    let L := commonLaw (fun z=>p z.1*p z.2) (ownUnionReceipt pre om) d (l,r,true)
    oneReturnEvent L (fun z=>om z.1=true ∧ om z.2=false) = x*(1-y)/(1-x*y) ∧
    oneReturnEvent L (fun z=>om z.1≠om z.2) = splitGivenUnion x y ∧
    oneReturnEvent L (fun z=>om z.1=false ∧ om z.2=true) = y*(1-x)/(1-x*y) := by
  classical
  dsimp only
  let w : A×A→ℝ := fun z=>p z.1*p z.2
  let rc := ownUnionReceipt pre om
  let x := forecast p pre om l
  let y := forecast p pre om r
  let m := prefixMass p pre l
  let n := prefixMass p pre r
  let C := (l,r,true)
  change 0<commonMass w rc C at M
  have arm (k : P) (b : Bool) :
      oneReturnEvent p (fun a=>pre a=k ∧ om a=b)=
        prefixMass p pre k*(if b then forecast p pre om k else 1-forecast p pre om k) := by
    have Z : oneReturnEvent p (fun a=>pre a=k ∧ om a=b)=bitMass p pre om k b := by
      unfold oneReturnEvent bitMass
      apply sum_congr rfl
      intro a _
      by_cases T : pre a=k ∧ om a=b <;> simp [T]
    rw [Z]
    have F := prefix_mass_times_forecast p pre om k p0
    cases b
    · have E := prefixMass_split p pre om k
      simp only [Bool.false_eq_true,if_false]
      nlinarith only [F,E]
    · simpa using F.symm
  have Pair (b c : Bool) :
      oneReturnEvent w (fun z=>(pre z.1=l ∧ om z.1=b) ∧ (pre z.2=r ∧ om z.2=c)) =
        (m*(if b then x else 1-x))*(n*(if c then y else 1-y)) := by
    rw [event_prod p (fun a=>pre a=l ∧ om a=b) (fun a=>pre a=r ∧ om a=c),arm,arm]
  let H : A×A→Prop := fun z=>pre z.1=l∧pre z.2=r
  let B : A×A→Prop := fun z=>H z ∧ om z.1=true ∧ om z.2=true
  have hEq : (fun z=>rc z=C ∨ B z)=H := by
    funext z
    apply propext
    cases X : om z.1 <;> cases Y : om z.2 <;> simp [rc,C,ownUnionReceipt,H,B,X,Y]
  have hD (z : A×A) : rc z=C → B z → False := by
    intro J K
    simpa [rc,C,ownUnionReceipt,K.2.1,K.2.2] using J
  have D := event_disjoint_add w (fun z=>rc z=C) B hD
  rw [hEq] at D
  have IH : oneReturnEvent w H=m*n := by
    exact event_prod p (fun a=>pre a=l) (fun a=>pre a=r)
  have IB : oneReturnEvent w B=(m*x)*(n*y) := by
    have T : B=(fun z=>(pre z.1=l ∧ om z.1=true) ∧ (pre z.2=r ∧ om z.2=true)) := by
      funext z
      exact propext (by dsimp [B,H]; tauto)
    rw [T]
    simpa using Pair true true
  rw [IH,IB] at D
  change m*n=commonMass w rc C+(m*x)*(n*y) at D
  have Den : commonMass w rc C=(m*n)*(1-x*y) := by nlinarith only [D]
  have mn : m*n≠0 := by
    intro Z
    rw [Den,Z,zero_mul] at M
    exact (lt_irrefl 0) M
  let F : A×A→Prop := fun z=>om z.1=true∧om z.2=false
  let G : A×A→Prop := fun z=>om z.1=false∧om z.2=true
  have EF : oneReturnEvent w (fun z=>rc z=C ∧ F z)=(m*x)*(n*(1-y)) := by
    have T : (fun z=>rc z=C ∧ F z)=
        (fun z=>(pre z.1=l ∧ om z.1=true) ∧ (pre z.2=r ∧ om z.2=false)) := by
      funext z
      apply propext
      cases X : om z.1 <;> cases Y : om z.2 <;> simp [rc,C,ownUnionReceipt,F,X,Y] <;> tauto
    rw [T]
    simpa using Pair true false
  have EG : oneReturnEvent w (fun z=>rc z=C ∧ G z)=(m*(1-x))*(n*y) := by
    have T : (fun z=>rc z=C ∧ G z)=
        (fun z=>(pre z.1=l ∧ om z.1=false) ∧ (pre z.2=r ∧ om z.2=true)) := by
      funext z
      apply propext
      cases X : om z.1 <;> cases Y : om z.2 <;> simp [rc,C,ownUnionReceipt,G,X,Y] <;> tauto
    rw [T]
    simpa using Pair false true
  have Es : (fun z=>rc z=C ∧ om z.1≠om z.2)=
      (fun z=>(rc z=C ∧ F z)∨(rc z=C ∧ G z)) := by
    funext z
    apply propext
    cases X : om z.1 <;> cases Y : om z.2 <;> simp [F,G,X,Y]
  have Disj (z : A×A) : (rc z=C ∧ F z)→(rc z=C ∧ G z)→False := by
    intro J K
    have R := J.2.1.symm.trans K.2.1
    contradiction
  change oneReturnEvent (commonLaw w rc d C) F = x*(1-y)/(1-x*y) ∧
     oneReturnEvent (commonLaw w rc d C) (fun z=>om z.1≠om z.2)=splitGivenUnion x y ∧
     oneReturnEvent (commonLaw w rc d C) G=y*(1-x)/(1-x*y)
  refine ⟨?_,?_,?_⟩
  · rw [actual_event_law_quotient w rc d C M F,EF,Den]
    rw [show (m*x)*(n*(1-y))=(m*n)*(x*(1-y)) by ring]
    exact mul_div_mul_left _ _ mn
  · rw [actual_event_law_quotient w rc d C M,Es,event_disjoint_add _ _ _ Disj,EF,EG,Den]
    unfold splitGivenUnion
    rw [show (m*x)*(n*(1-y))+(m*(1-x))*(n*y)=(m*n)*(x+y-2*x*y) by ring]
    exact mul_div_mul_left _ _ mn
  · rw [actual_event_law_quotient w rc d C M G,EG,Den]
    rw [show (m*(1-x))*(n*y)=(m*n)*(y*(1-x)) by ring]
    exact mul_div_mul_left _ _ mn

end FranklV22YZExteriorActualMarkedReferenceLaw
#print axioms FranklV22YZExteriorActualMarkedReferenceLaw.actual_original_own_union_reference
