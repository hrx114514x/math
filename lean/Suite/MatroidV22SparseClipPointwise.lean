import Suite.MatroidV10SparseMergeClips

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E I : Type}

/-- Retain the pointwise loss bound of the coordinatewise-minimum
merge, so that prescribed-edge losses can be subtracted only on their
own disjoint candidate family before merging. -/
theorem sparse_merge_clips_pointwise
    (T : Finset I) (x : E→ℝ) (hx : ∀ e,0≤x e)
    (z : I→E→ℝ) (hz : ∀ i∈T,∀ e,0≤z i e ∧ z i e≤x e) :
    ∃ y : E→ℝ, (∀ e,0≤y e ∧ y e≤x e) ∧
      (∀ i∈T,∀ e,y e≤z i e) ∧
      ∀ e,x e-y e≤∑ i∈T,(x e-z i e) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨x,fun e => ⟨hx e,le_rfl⟩,by simp,by simp⟩
  | @insert i T hi ih =>
    obtain ⟨w,hw,hwL,hwCost⟩ := ih (fun j hj => hz j (Finset.mem_insert_of_mem hj))
    have hI := hz i (Finset.mem_insert_self _ _)
    let y (e : E) := min (w e) (z i e)
    refine ⟨y,fun e => ⟨le_min (hw e).1 (hI e).1,(min_le_left _ _).trans (hw e).2⟩,?_,?_⟩
    · intro j hj e
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hwL j hj e)
    · intro e
      rw [Finset.sum_insert hi]
      change x e-min (w e) (z i e)≤_
      rcases le_total (w e) (z i e) with he|he
      · rw [min_eq_left he]
        linarith only [hwCost e,(hI e).2]
      · rw [min_eq_right he]
        have h := hwCost e
        linarith only [h,(hw e).2]

#print axioms sparse_merge_clips_pointwise
end
end MatroidBounds
