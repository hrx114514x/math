import Suite.FranklV22YZExteriorReturnedHistoryFactor
import Suite.FranklV22YZPoolCountTransfer
import Mathlib.Tactic.Convert

namespace FranklV22YZExteriorActualOneActive
open Finset FranklV22YZExteriorReturnedPoolProjection
open FranklV22ThreeCopyFairReturns FranklV22YZLateS30LiteralPrefix
open scoped BigOperators
variable {A : Type*} [Fintype A]

def actualCountUnionReceipt {m n : ℕ}
    (H : A→Fin m→Bool) (X : A→Fin n→Bool) (z : A×A) :
    (Fin m→ℕ) × (Fin n→Bool) :=
  (fun i=> (if H z.1 i then 1 else 0)+(if H z.2 i then 1 else 0),
    fun i=>X z.1 i || X z.2 i)

omit [Fintype A] in
theorem actual_count_union_receipt_swap {m n : ℕ}
    (H : A→Fin m→Bool) (X : A→Fin n→Bool) (z : A×A) :
    actualCountUnionReceipt H X z.swap=actualCountUnionReceipt H X z := by
  apply Prod.ext <;> funext i
  · exact Nat.add_comm _ _
  · exact Bool.or_comm _ _

theorem actual_iid_one_active_orientation {m n : ℕ}
    (p : A→ℝ) (defaultPair : A×A) (H : A→Fin m→Bool) (X : A→Fin n→Bool)
    (on : A→Bool) (r : (Fin m→ℕ) × (Fin n→Bool))
    (r0 : 0 < commonMass (fun z=>p z.1*p z.2) (actualCountUnionReceipt H X) r)
    (s0 : 0 < oneReturnEvent (commonLaw (fun z=>p z.1*p z.2)
      (actualCountUnionReceipt H X) defaultPair r) (fun z=>on z.1≠on z.2)) :
    let q := commonLaw (fun z=>p z.1*p z.2) (actualCountUnionReceipt H X) defaultPair r
    oneReturnEvent q (second_active on) / oneReturnEvent q (fun z=>on z.1≠on z.2) = 1/2 := by
  classical
  let L : A×A→ℝ := fun z=>p z.1*p z.2
  let rcpt := actualCountUnionReceipt H X
  let d := commonMass L rcpt r
  have M (P : A×A→Prop) :
      oneReturnEvent (commonLaw L rcpt defaultPair r) P =
        (∑ z : A×A,if rcpt z=r ∧ P z then L z else 0)/d := by
    unfold oneReturnEvent
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro z _
    by_cases J : rcpt z=r <;> by_cases K : P z <;>
      simp [commonLaw,commonJoint,show commonMass L rcpt r ≠ 0 from r0.ne',d,J,K]
  dsimp only
  change oneReturnEvent (commonLaw L rcpt defaultPair r) _ /
      oneReturnEvent (commonLaw L rcpt defaultPair r) _ = _
  rw [M,M,div_div_div_cancel_right₀ r0.ne']
  change 0 < oneReturnEvent (commonLaw L rcpt defaultPair r) (fun z=>on z.1≠on z.2) at s0
  rw [M] at s0
  have S := (div_pos_iff.mp s0).resolve_right (fun h=>(not_lt_of_ge r0.le) h.2) |>.1
  have T := FranklV22YZPoolCountTransfer.weighted_split_omission_half L rcpt on r
      (fun z=>mul_comm _ _) (actual_count_union_receipt_swap H X)
  have U := T (by convert S)
  convert U

theorem actual_iid_all_first_arms_inactive {m n : ℕ} (k : ℕ)
    (p : A→ℝ) (defaultPair : A×A) (H : A→Fin m→Bool) (X : A→Fin n→Bool)
    (on : A→Bool) (r : (Fin m→ℕ) × (Fin n→Bool))
    (r0 : 0 < commonMass (fun z=>p z.1*p z.2) (actualCountUnionReceipt H X) r)
    (s0 : 0 < oneReturnEvent (commonLaw (fun z=>p z.1*p z.2)
      (actualCountUnionReceipt H X) defaultPair r) (fun z=>on z.1≠on z.2)) :
    let q := commonLaw (fun z=>p z.1*p z.2) (actualCountUnionReceipt H X) defaultPair r
    returnRectangle (k:=k) q (fun _=>second_active on) /
      returnRectangle (k:=k) q (fun _ z=>on z.1≠on z.2) = (1/(2:ℝ))^k := by
  dsimp only
  rw [return_rectangle_factor,return_rectangle_factor,← Finset.prod_div_distrib]
  simp_rw [actual_iid_one_active_orientation p defaultPair H X on r r0 s0]
  simp
/-- On a one-active return, literal empty first-arm pools correspond to the
second orientation, provided inactive arms are empty and active arms nonempty. -/
theorem actual_iid_empty_first_pool {m n : ℕ} (k : ℕ)
    (p : A→ℝ) (defaultPair : A×A) (H : A→Fin m→Bool) (X : A→Fin n→Bool)
    (on : A→Bool) (r : (Fin m→ℕ) × (Fin n→Bool))
    (Inactive : ∀ a,on a=false→(∀ i,H a i=false) ∧ (∀ i,X a i=false))
    (Active : ∀ a,on a=true→(∃ i,H a i=true) ∨ (∃ i,X a i=true))
    (r0 : 0 < commonMass (fun z=>p z.1*p z.2) (actualCountUnionReceipt H X) r)
    (s0 : 0 < oneReturnEvent (commonLaw (fun z=>p z.1*p z.2)
      (actualCountUnionReceipt H X) defaultPair r) (fun z=>on z.1≠on z.2)) :
    let q := commonLaw (fun z=>p z.1*p z.2) (actualCountUnionReceipt H X) defaultPair r
    (∑ z : Fin k→A×A, if (∀ j,on (z j).1≠on (z j).2) ∧
      (∀ i,FranklV22YZExteriorActualCross.actualReturnedPoolHigh
        (fun (z : Fin k→A×A) j a=>H (if a=0 then (z j).1 else (z j).2)) z i=false) ∧
      (∀ i,FranklV22YZExteriorActualCross.actualReturnedPoolExterior
        (fun (z : Fin k→A×A) j a=>X (if a=0 then (z j).1 else (z j).2)) z i=false)
      then ∏ j,q (z j) else 0) /
      returnRectangle (k:=k) q (fun _ z=>on z.1≠on z.2) = (1/(2:ℝ))^k := by
  classical
  have T := actual_iid_all_first_arms_inactive k p defaultPair H X on r r0 s0
  dsimp only at T ⊢
  rw [←T]
  congr 1
  unfold returnRectangle
  apply sum_congr rfl
  intro z _
  have sameIf {P Q : Prop} {DP : Decidable P} {DQ : Decidable Q} {v : ℝ}
      (E : P ↔ Q) : @ite ℝ P DP v 0 = @ite ℝ Q DQ v 0 := by
    by_cases h : P
    · rw [if_pos h,if_pos (E.mp h)]
    · rw [if_neg h,if_neg (fun q=>h (E.mpr q))]
  refine sameIf ?_
  simp only [FranklV22YZExteriorActualCross.actualReturnedPoolHigh,
      FranklV22YZExteriorActualCross.actualReturnedPoolExterior,
      FranklV22YZExteriorActualCross.returnPooledBit, if_pos rfl, if_true, decide_eq_false_iff_not]
  constructor
  · rintro ⟨S,P,Q⟩ j
    have F : on (z j).1=false := by
      cases C : on (z j).1 with
      | false => rfl
      | true =>
        exfalso
        rcases Active _ C with ⟨i,I⟩ | ⟨i,I⟩
        · exact P i ⟨j,I⟩
        · exact Q i ⟨j,I⟩
    exact ⟨F, by cases C : on (z j).2 with
      | false => exact ((S j) (F.trans C.symm)).elim
      | true => rfl⟩
  · intro S
    refine ⟨fun j=>by rw [(S j).1,(S j).2]; decide,?_,?_⟩
    · rintro i ⟨j,J⟩
      simp [(Inactive _ (S j).1).1 i] at J
    · rintro i ⟨j,J⟩
      simp [(Inactive _ (S j).1).2 i] at J
 
end FranklV22YZExteriorActualOneActive
#print axioms FranklV22YZExteriorActualOneActive.actual_iid_all_first_arms_inactive
#print axioms FranklV22YZExteriorActualOneActive.actual_iid_empty_first_pool
