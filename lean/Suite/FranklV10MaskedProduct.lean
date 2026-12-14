import Suite.FranklV10MaskedConstants

namespace FranklV10MaskedProduct
open Finset
noncomputable section
variable {U V A B C : Type*}

/-- Event mass as a finite sum of indicators: no assumption of nonempty
cells or strictly positive atoms. -/
def eventMass (S : Finset U) (p : U → ℝ) (P : U → Prop) [DecidablePred P] : ℝ :=
  ∑ i∈S, if P i then p i else 0

/-- Exact independent cell multiplication. The right event may already
be a partially observed mask selected by the left history. -/
theorem product_cells (S : Finset U) (T : Finset V) (p : U→ℝ) (q : V→ℝ)
    (P : U→Prop) (Q : V→Prop) [DecidablePred P] [DecidablePred Q] :
    eventMass (S×ˢT) (fun ij => p ij.1*q ij.2) (fun ij => P ij.1 ∧ Q ij.2) =
      eventMass S p P * eventMass T q Q := by
  unfold eventMass
  rw [Finset.sum_product, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  by_cases h : P i <;> by_cases k : Q j <;> simp [h,k]

/-- Conditional means in an independent pair conditioned on a left
history and a chosen coarsening of the right history. In particular,
the conditional intersection probability is the product of forecasts. -/
theorem conditional_intersection (S : Finset U) (T : Finset V) (p : U→ℝ)
    (q : V→ℝ) (left : U→A) (right : V→B) (mask : A→B→C)
    [DecidableEq A] [DecidableEq C] (u : A) (v : C) (X : U→Prop) (Y : V→Prop)
    [DecidablePred X] [DecidablePred Y] :
    eventMass (S×ˢT) (fun ij => p ij.1*q ij.2)
      (fun ij => (left ij.1=u ∧ X ij.1) ∧ (mask u (right ij.2)=v ∧ Y ij.2)) /
    eventMass (S×ˢT) (fun ij => p ij.1*q ij.2) (fun ij => left ij.1=u ∧ mask u (right ij.2)=v) =
      (eventMass S p (fun i => left i=u ∧ X i)/eventMass S p (fun i => left i=u)) *
      (eventMass T q (fun j => mask u (right j)=v ∧ Y j) /eventMass T q (fun j => mask u (right j)=v)) := by
  rw [product_cells S T p q (fun i => left i=u ∧ X i) (fun j => mask u (right j)=v ∧ Y j),
    product_cells S T p q (fun i => left i=u) (fun j => mask u (right j)=v),mul_div_mul_comm]

end
end FranklV10MaskedProduct
#print axioms FranklV10MaskedProduct.conditional_intersection
