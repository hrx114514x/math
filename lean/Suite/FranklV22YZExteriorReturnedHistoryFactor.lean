import Suite.FranklV22YZLateS30LiteralPrefix
import Suite.FranklV22YZExteriorReturnedPoolProjection

namespace FranklV22YZExteriorReturnedPoolProjection
open Finset
open scoped BigOperators
open FranklV22YZLateS30LiteralPrefix (commonMass commonLaw)

variable {A R : Type*} [Fintype A]

noncomputable def returnRectangle {k : ℕ} (q : A→ℝ) (P : Fin k→A→Prop) : ℝ := by
  classical
  exact ∑ z : Fin k→A, if ∀ j,P j (z j) then ∏ j,q (z j) else 0

noncomputable def oneReturnEvent (q : A→ℝ) (P : A→Prop) : ℝ := by
  classical
  exact ∑ z,if P z then q z else 0

theorem return_rectangle_factor {k : ℕ} (q : A→ℝ) (P : Fin k→A→Prop) :
    returnRectangle q P = ∏ j,oneReturnEvent q (P j) := by
  classical
  unfold returnRectangle oneReturnEvent
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro z _
  by_cases H : ∀ j,P j (z j)
  · rw [if_pos H]
    exact prod_congr rfl (fun j _=> (if_pos (H j)).symm)
  · rw [if_neg H]
    push_neg at H
    obtain ⟨j,J⟩ := H
    symm
    apply prod_eq_zero (mem_univ j)
    exact if_neg J

/-- The actual ordered independent returns from the original iid pair, at
one receipt. Refining by each return's own observation preserves the product,
at every history vector having positive joint mass. The receipt remains fixed. -/
theorem actual_return_histories_rectangle_factor {k : ℕ} {T : Type*}
    (p : A→ℝ) (receipt : A×A→R) (defaultPair : A×A) (r : R)
    (hist : Fin k→A×A→T) (u : Fin k→T) (E : Fin k→A×A→Prop)
    (_pos : 0 < returnRectangle (commonLaw (fun z=>p z.1*p z.2) receipt defaultPair r)
      (fun j z=>hist j z=u j)) :
    let q := commonLaw (fun z=>p z.1*p z.2) receipt defaultPair r
    returnRectangle q (fun j z=>hist j z=u j ∧ E j z) /
      returnRectangle q (fun j z=>hist j z=u j) =
      ∏ j,oneReturnEvent q (fun z=>hist j z=u j ∧ E j z) /
        oneReturnEvent q (fun z=>hist j z=u j) := by
  change returnRectangle _ _ / returnRectangle _ _ = _
  rw [return_rectangle_factor,return_rectangle_factor,Finset.prod_div_distrib]

/-- Under the original product law, before seeing the receipt, the two next
bits given their respective own histories have product probabilities. -/
theorem actual_input_pair_forecast_factor {T : Type*}
    (p : A→ℝ) (hist : A→T) (b : A→Bool) (l r : T) (s t : Bool) :
    let q : A×A→ℝ := fun z=>p z.1*p z.2
    oneReturnEvent q (fun z=>hist z.1=l ∧ hist z.2=r ∧ b z.1=s ∧ b z.2=t) /
      oneReturnEvent q (fun z=>hist z.1=l ∧ hist z.2=r) =
      (oneReturnEvent p (fun a=>hist a=l ∧ b a=s) / oneReturnEvent p (fun a=>hist a=l)) *
      (oneReturnEvent p (fun a=>hist a=r ∧ b a=t) / oneReturnEvent p (fun a=>hist a=r)) := by
  classical
  have F (P Q : A→Prop) :
      oneReturnEvent (fun z : A×A=>p z.1*p z.2) (fun z=>P z.1 ∧ Q z.2) =
        oneReturnEvent p P * oneReturnEvent p Q := by
    unfold oneReturnEvent
    rw [Fintype.sum_prod_type,Finset.sum_mul]
    apply sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro a' _
    by_cases L : P a <;> by_cases R : Q a' <;> simp [L,R]
  dsimp only
  have J : (fun z : A×A=>hist z.1=l ∧ hist z.2=r ∧ b z.1=s ∧ b z.2=t) =
      (fun z : A×A=>(hist z.1=l ∧ b z.1=s) ∧ (hist z.2=r ∧ b z.2=t)) := by
    funext z
    exact propext (by tauto)
  rw [J, F (fun a=>hist a=l ∧ b a=s) (fun a=>hist a=r ∧ b a=t),
    F (fun a=>hist a=l) (fun a=>hist a=r),mul_div_mul_comm]

end FranklV22YZExteriorReturnedPoolProjection
#print axioms FranklV22YZExteriorReturnedPoolProjection.actual_return_histories_rectangle_factor
#print axioms FranklV22YZExteriorReturnedPoolProjection.actual_input_pair_forecast_factor
