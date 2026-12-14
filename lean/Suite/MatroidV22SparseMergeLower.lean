import Suite.MatroidV10SparseResidualActual

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E I : Type} [Fintype E] [DecidableEq E]

/-- Merge actual clips by coordinatewise minima, paying no more than the
    sum of their losses. It applies equally to colors or individual
    exceptional direct summands. -/
theorem sparse_merge_rank_clips_preserves_lower
    (T : Finset I) (x : E → ℝ) (hx : ∀ e,0≤x e)
    (z : I → E → ℝ) (hz : ∀ i∈T, ∀ e,0≤z i e ∧ z i e≤x e) :
    ∃ y : E → ℝ, (∀ e,0≤y e ∧ y e≤x e) ∧ (∀ i∈T, ∀ e, y e≤z i e) ∧
      (∀ e w,w≤x e → (∀ i∈T,w≤z i e) → w≤y e) ∧
      rankLoad x Finset.univ-rankLoad y Finset.univ ≤
        ∑ i ∈ T,(rankLoad x Finset.univ-rankLoad (z i) Finset.univ) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨x,fun e => ⟨hx e,le_rfl⟩,by simp,fun _ _ hw _ => hw,by simp⟩
  | @insert i T hi ih =>
    obtain ⟨w,hw,hwL,hwKeep,hwCost⟩ := ih (fun j hj => hz j (Finset.mem_insert_of_mem hj))
    have hI := hz i (Finset.mem_insert_self _ _)
    let y (e : E) := min (w e) (z i e)
    refine ⟨y,fun e => ⟨le_min (hw e).1 (hI e).1,(min_le_left _ _).trans (hw e).2⟩,?_,?_,?_⟩
    · intro j hj e
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hwL j hj e)
    · intro e a ha h
      exact le_min (hwKeep e a ha (fun i hi => h i (Finset.mem_insert_of_mem hi)))
        (h i (Finset.mem_insert_self _ _))
    · have hLoss : rankLoad x Finset.univ-rankLoad y Finset.univ ≤
          (rankLoad x Finset.univ-rankLoad w Finset.univ)+(rankLoad x Finset.univ-rankLoad (z i) Finset.univ) := by
        unfold rankLoad
        rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro e _
        change x e - min (w e) (z i e) ≤ (x e-w e)+(x e-z i e)
        rcases le_total (w e) (z i e) with h|h
        · rw [min_eq_left h]
          linarith only [(hI e).2]
        · rw [min_eq_right h]
          linarith only [(hw e).2]
      rw [Finset.sum_insert hi]
      linarith only [hLoss,hwCost]


#print axioms sparse_merge_rank_clips_preserves_lower
end
end MatroidBounds
