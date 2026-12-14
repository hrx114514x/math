import Suite.FranklJoinGrid
import Mathlib.Data.Fintype.BigOperators

namespace FranklJoinGrid
open Finset
open scoped Classical
noncomputable section

variable {I T : Type*} [Fintype I] [DecidableEq I] [DecidableEq T]

/-- Counting uniform samples below a principal box multiplies the exact
integer sizes of its chain factors. -/
theorem box_card (n : I → ℕ) (u : Grid n) :
    ((Finset.univ : Finset (Grid n)).filter (fun x => x ≤ u)).card =
      ∏ i, ((u i).val+1) := by
  let S := (Finset.univ : Finset (Grid n)).filter (fun x => x ≤ u)
  let e : (↑S : Type _) ≃ ((i : I) → Fin ((u i).val+1)) :=
    { toFun := fun x i =>
        ⟨(x.val i).val, Nat.lt_succ_of_le ((mem_filter.mp x.property).2 i)⟩
      invFun := fun y =>
        ⟨fun i => ⟨(y i).val, (y i).isLt.trans_le (Nat.succ_le_of_lt (u i).isLt)⟩,
          mem_filter.mpr ⟨mem_univ _, fun i => Nat.le_of_lt_succ (y i).isLt⟩⟩
      left_inv := fun x => Subtype.ext (funext (fun i => Fin.ext rfl))
      right_inv := fun y => funext (fun i => Fin.ext rfl) }
  change S.card = _
  rw [← Fintype.card_coe S, Fintype.card_congr e, Fintype.card_pi]
  simp

/-- Section 6 of chains/exact.md: the proportion of distinct family members
omitting a point equals the product of the normalized absence-box sizes. -/
theorem box_uniform_output_frequency (n : I → ℕ) (F : Grid n → Finset T)
    (hF : ∀ a b, F (a ⊔ b) = F a ∪ F b) (hinj : Function.Injective F) (t : T) :
    (∀ a, t ∈ F a) ∨
      ∃ u : Grid n, (∀ a, t ∉ F a ↔ a ≤ u) ∧
        (((Finset.univ.image F).filter (fun A => t ∉ A)).card : ℝ) /
          ((Finset.univ.image F).card : ℝ) =
        ∏ i, (((u i).val : ℝ)+1)/(n i+1) := by
  rcases absence_rectangle F hF t with h | ⟨u, hu⟩
  · exact Or.inl h
  right
  refine ⟨u, hu, ?_⟩
  have heq : ((Finset.univ.image F).filter (fun A => t ∉ A)) =
      (((Finset.univ : Finset (Grid n)).filter (fun a => a ≤ u)).image F) := by
    ext A
    constructor
    · intro hA
      obtain ⟨a,_,rfl⟩ := mem_image.mp (mem_filter.mp hA).1
      exact mem_image.mpr
        ⟨a, mem_filter.mpr ⟨mem_univ _,(hu a).mp (mem_filter.mp hA).2⟩,rfl⟩
    · intro hA
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hA
      exact mem_filter.mpr ⟨mem_image.mpr ⟨a,mem_univ _,rfl⟩,
        (hu a).mpr (mem_filter.mp ha).2⟩
  rw [heq, card_image_of_injective _ hinj, card_image_of_injective _ hinj, box_card,
    card_univ, Fintype.card_pi]
  simp only [Fintype.card_fin, Nat.cast_prod, Nat.cast_add, Nat.cast_one]
  rw [Finset.prod_div_distrib]

end
end FranklJoinGrid

#print axioms FranklJoinGrid.box_card
#print axioms FranklJoinGrid.box_uniform_output_frequency
