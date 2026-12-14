import Suite.MatroidV22SparseMixedDirectRank

namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {C B E : Type} [Fintype C] [DecidableEq C]

/-- Reserve one entire original color. The element-specific exception
count increases by at most one, regardless of the other elements. -/
theorem sparse_reserve_one_color
    (part : C → E → B) (exceptional : C → B → Prop) (reserved : C) (h : ℕ)
    (hBound : ∀ e, ((Finset.univ : Finset C).filter (fun c => exceptional c (part c e))).card + 1≤h) :
    let retained : C → B → Prop := fun c b => c=reserved ∨ exceptional c b
    (∀ b,retained reserved b) ∧
      (∀ c b, ¬retained c b → ¬exceptional c b) ∧
      ∀ e, ((Finset.univ : Finset C).filter (fun c => retained c (part c e))).card≤h := by
  classical
  dsimp only
  refine ⟨fun _ => Or.inl rfl,fun _ _ hNot hExc => hNot (Or.inr hExc),?_⟩
  intro e
  let F := (Finset.univ : Finset C).filter (fun c => exceptional c (part c e))
  have he : ((Finset.univ : Finset C).filter (fun c => c=reserved ∨ exceptional c (part c e))) =
      insert reserved F := by ext c; simp [F]
  rw [he]
  have hb : (insert reserved F).card≤F.card+1 := Finset.card_insert_le _ _
  exact hb.trans (hBound e)

#print axioms sparse_reserve_one_color
end
end MatroidBounds
