import Mathlib.Tactic
open scoped BigOperators
namespace FranklV22ThreeCopyPairHistory
def mass {A : Type*} [Fintype A] (p : A → ℝ) (F : A → Prop) [DecidablePred F] :=
  ∑ a, if F a then p a else 0
theorem product_history {A : Type*} [Fintype A] (p : A → ℝ)
    (F G : A → Prop) [DecidablePred F] [DecidablePred G] :
    mass (fun z : A × A => p z.1 * p z.2) (fun z => F z.1 ∧ G z.2) =
      mass p F * mass p G := by
  unfold mass
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hf : F a <;> by_cases hg : G b <;> simp [hf,hg]
theorem actual_conditional_product {A : Type*} [Fintype A] (p : A → ℝ)
    (F G B C : A → Prop) [DecidablePred F] [DecidablePred G] [DecidablePred B] [DecidablePred C] :
    mass (fun z : A × A => p z.1 * p z.2) (fun z => (F z.1 ∧ B z.1) ∧ (G z.2 ∧ C z.2)) /
      mass (fun z : A × A => p z.1 * p z.2) (fun z => F z.1 ∧ G z.2) =
      (mass p (fun a => F a ∧ B a) / mass p F) * (mass p (fun a => G a ∧ C a) / mass p G) := by
  rw [product_history p F G, product_history p (fun a => F a ∧ B a) (fun a => G a ∧ C a), div_mul_div_comm]
end FranklV22ThreeCopyPairHistory
#print axioms FranklV22ThreeCopyPairHistory.actual_conditional_product
