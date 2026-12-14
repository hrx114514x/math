import Suite.MatroidV10SparseTransversalCoupling
open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E F V : Type} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]

/-- Fractional feasibility transports to a retained color with parallel
copies and the weighted objective is unchanged. -/
theorem sparse_copy_retained_feasibility
    (π : F → E) (x : E → ℝ) (w : F → ℝ) (hw : ∀ f,0≤w f)
    (hFiber : ∀ e,rankLoad w (Finset.univ.filter (fun f => π f=e))=x e)
    (r : Finset E → ℕ) (hx : ∀ A,rankLoad x A≤r A) :
    ∀ S : Finset F,rankLoad w S≤r (S.image π) := by
  classical
  intro S
  have hMass : rankLoad w S = ∑ e ∈ S.image π, rankLoad w (S.filter (fun f => π f=e)) := by
    unfold rankLoad
    exact (Finset.sum_fiberwise_of_maps_to (fun f hf => Finset.mem_image.mpr ⟨f,hf,rfl⟩) w).symm
  rw [hMass]
  apply le_trans _ (hx (S.image π))
  apply Finset.sum_le_sum
  intro e he
  rw [← hFiber e]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ (Finset.subset_univ _))
    (fun f _ _ => hw f)

theorem sparse_copy_fractional_objective
    (π : F → E) (x q : E → ℝ) (w : F → ℝ)
    (hFiber : ∀ e,rankLoad w (Finset.univ.filter (fun f => π f=e))=x e) :
    (∑ f : F,q (π f)*w f)=∑ e : E,q e*x e := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ π]
  apply Finset.sum_congr rfl
  intro e _
  rw [← hFiber e,rankLoad,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f hf
  rw [(Finset.mem_filter.mp hf).2]

/-- A reserved original color guarantees that independent copies have
distinct underlying labels, and their objective is preserved. -/
theorem sparse_copy_reserved_projection
    (π : F → E) (r : Finset E → ℕ) (hc : ∀ A,r A≤A.card)
    (S : Finset F) (hInd : r (S.image π)=S.card) (q : E → ℝ) :
    Set.InjOn π (↑S : Set F) ∧ (S.image π).card=S.card ∧
      rankLoad q (S.image π)=rankLoad (fun f => q (π f)) S := by
  classical
  have hCard : (S.image π).card=S.card := le_antisymm Finset.card_image_le (hInd ▸ hc (S.image π))
  have hInj : Set.InjOn π (↑S : Set F) := Finset.card_image_iff.mp hCard
  exact ⟨hInj,hCard,Finset.sum_image hInj⟩

/-- If copies use distinct resolved slots and project injectively, they
give an original matching, not just a capacity certificate. -/
theorem sparse_copy_resolved_matching
    (π : F → E) (slot : F → V) (adj : E → V → Prop)
    (S : Finset F) (hπ : Set.InjOn π (↑S : Set F)) (hSlot : Set.InjOn slot (↑S : Set F))
    (hAdj : ∀ f∈S,adj (π f) (slot f)) :
    ∃ a : E → Option V, Set.InjOn a (↑(S.image π) : Set E) ∧
      ∀ e∈S.image π,∃ v,a e=some v ∧ adj e v := by
  classical
  have hLift : ∀ e ∈ S.image π,∃ f∈S,π f=e := fun _ he => Finset.mem_image.mp he
  let pre (e : E) (he : e∈S.image π) := Classical.choose (hLift e he)
  let a (e : E) := if he : e∈S.image π then some (slot (pre e he)) else none
  have hPre (e : E) (he : e∈S.image π) : pre e he∈S ∧ π (pre e he)=e :=
    Classical.choose_spec (hLift e he)
  refine ⟨a,?_,?_⟩
  · intro e he f hf hEq
    change e∈S.image π at he
    change f∈S.image π at hf
    have hh : slot (pre e he)=slot (pre f hf) := by
      simpa only [a,dif_pos he,dif_pos hf,Option.some.injEq] using hEq
    exact (hPre e he).2.symm.trans ((congrArg π
      (hSlot (hPre e he).1 (hPre f hf).1 hh)).trans (hPre f hf).2)
  · intro e he
    refine ⟨slot (pre e he),by simp only [a,dif_pos he],?_⟩
    have hh := hAdj (pre e he) (hPre e he).1
    rw [(hPre e he).2] at hh
    exact hh

#print axioms sparse_copy_retained_feasibility
#print axioms sparse_copy_fractional_objective
#print axioms sparse_copy_reserved_projection
#print axioms sparse_copy_resolved_matching
end
end MatroidBounds
