import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Sym.Card
namespace LeanSuite.PPTSlot
open Equiv
noncomputable section
variable {B : Type} [Fintype B] [DecidableEq B]

theorem seed_swap_trans {X : Type} [DecidableEq X] (G : Subgroup (Equiv.Perm X))
    {a b c : X} (h₁ : Equiv.swap a b∈G) (h₂ : Equiv.swap b c∈G) : Equiv.swap a c∈G := by
  rcases eq_or_ne a b with rfl|ab
  · exact h₂
  rcases eq_or_ne a c with rfl|ac
  · rw [Equiv.swap_self]
    exact G.one_mem
  rw [Equiv.swap_comm,←Equiv.swap_mul_swap_mul_swap ab ac]
  exact G.mul_mem (G.mul_mem h₂ h₁) h₂

/-- The exact singleton–pair graph generates all permutations, once
the loops of both orientations at every genuine pair are in the image. -/
theorem seed_singleton_pair_transpositions_generate
    (G : Subgroup (Equiv.Perm (Sym2 B)))
    (h : ∀ i j : B, i≠j → Equiv.swap (Sym2.mk (i,i)) (Sym2.mk (i,j))∈G) : G=⊤ := by
  have anyhand (i j : B) : Equiv.swap (Sym2.mk (i,i)) (Sym2.mk (i,j))∈G := by
    by_cases e : i=j
    · subst j; rw [Equiv.swap_self]; exact G.one_mem
    · exact h i j e
  have dag (i j : B) : Equiv.swap (Sym2.mk (i,i)) (Sym2.mk (j,j))∈G := by
    apply seed_swap_trans G (anyhand i j)
    rw [Equiv.swap_comm,show Sym2.mk (i,j)=Sym2.mk (j,i) from Sym2.eq_swap]
    exact anyhand j i
  have any (p q : Sym2 B) : Equiv.swap p q∈G := by
    induction p using Sym2.ind with
    | _ i j =>
      induction q using Sym2.ind with
      | _ k l =>
        apply seed_swap_trans G _ (anyhand k l)
        apply seed_swap_trans G _ (dag i k)
        rw [Equiv.swap_comm]
        exact anyhand i j
  apply top_unique
  intro f hf
  clear hf
  induction f using Equiv.Perm.swap_induction_on with
  | one => exact G.one_mem
  | swap_mul p i j neq ih =>
    exact G.mul_mem (any i j) ih

#print axioms seed_singleton_pair_transpositions_generate
end
end LeanSuite.PPTSlot
