import Suite.MatroidV22SparseMixedDirectRank

open scoped BigOperators
namespace MatroidBounds
noncomputable section
set_option linter.unusedSectionVars false
variable {E F B C V : Type} [Fintype B] [DecidableEq B] [DecidableEq E] [DecidableEq F]
variable [Fintype E] [Fintype F] [DecidableEq V]

theorem sparse_copy_image_component
    (π : F → E) (part : E → B) (S : Finset F) (b : B) :
    (S.filter (fun f => part (π f)=b)).image π=(S.image π).filter (fun e => part e=b) := by
  classical
  ext e
  constructor
  · intro h
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hf,hb⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem π hf,hb⟩
  · intro h
    obtain ⟨he,hb⟩ := Finset.mem_filter.mp h
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨hf,hb⟩,rfl⟩

/-- A reserved color prevents duplicate original labels, and literal
matchings in each resolved block prove independence in each original color. -/
theorem sparse_mixed_copy_projection
    (π : F → E) (part : C → E → B) (r : C × B → Finset E → ℕ) (hr : FiniteRankAxioms r)
    (rc : C × B → Finset F → ℕ) (hrc : FiniteRankAxioms rc)
    (retained : C → B → Prop) (reserved : C) (hReserved : ∀ b,retained reserved b)
    (slot : C → F → V) (adj : C → B → E → V → Prop)
    (hLift : ∀ c b, retained c b → ∀ S,rc (c,b) S=r (c,b) (S.image π))
    (hResolved : ∀ c b, ¬retained c b → ∀ S,rc (c,b) S = (S.image (slot c)).card)
    (hAdj : ∀ c f,¬retained c (part c (π f)) → adj c (part c (π f)) (π f) (slot c f))
    (hMatch : ∀ c b, ¬retained c b → ∀ (S : Finset E), (∀ e∈S,part c e=b) →
       ∀ a : E → Option V, Set.InjOn a (↑S : Set E) →
       (∀ e∈S,∃ v,a e=some v ∧ adj c b e v) → r (c,b) S=S.card)
    (S : Finset F) (hS : ∀ c, sparseDirectRank (fun i => part i ∘ π) rc c S=S.card)
    (q : E → ℝ) :
    (∀ c, sparseDirectRank part r c (S.image π)=(S.image π).card) ∧
      rankLoad q (S.image π)=rankLoad (q ∘ π) S := by
  classical
  have hR : sparseDirectRank part r reserved (S.image π)=S.card := by
    rw [← hS reserved]
    unfold sparseDirectRank
    apply Finset.sum_congr rfl
    intro b _
    rw [hLift reserved b (hReserved b)]
    change r (reserved,b) ((S.image π).filter (fun e => part reserved e=b)) = r (reserved,b) ((S.filter (fun f => part reserved (π f)=b)).image π)
    rw [sparse_copy_image_component]
  have hCardR := (sparse_direct_rank_axioms part r hr).cardLe reserved
  obtain ⟨hInj,hCard,hObj⟩ := sparse_copy_reserved_projection π (sparseDirectRank part r reserved)
    hCardR S hR q
  refine ⟨fun c => (sparse_direct_rank_independent_iff part r hr c (S.image π)).mpr ?_,hObj⟩
  intro b
  let T := S.filter (fun f => part c (π f)=b)
  have hT : T⊆S := Finset.filter_subset _ _
  have hI : T.image π=(S.image π).filter (fun e => part c e=b) := sparse_copy_image_component π (part c) S b
  have hTInd : rc (c,b) T=T.card :=
    (sparse_direct_rank_independent_iff (fun i => part i ∘ π) rc hrc c S).mp (hS c) b
  rw [← hI]
  by_cases hb : retained c b
  · have hCardT : (T.image π).card=T.card := Finset.card_image_of_injOn
      (fun _ hf _ hg eq => hInj (hT hf) (hT hg) eq)
    exact ((hLift c b hb T).symm.trans hTInd).trans hCardT.symm
  · have hSlot : Set.InjOn (slot c) (↑T : Set F) := Finset.card_image_iff.mp
      ((hResolved c b hb T).symm.trans hTInd)
    obtain ⟨a,ha,hRep⟩ := sparse_copy_resolved_matching π (slot c) (adj c b) T
      (fun _ hf _ hg eq => hInj (hT hf) (hT hg) eq) hSlot (fun f hf => by
        have hTag : part c (π f)=b := (Finset.mem_filter.mp hf).2
        simpa [hTag] using hAdj c f (by simpa [hTag] using hb))
    exact hMatch c b hb (T.image π) (fun e he => by rw [hI] at he; exact (Finset.mem_filter.mp he).2) a ha hRep

#print axioms sparse_copy_image_component
#print axioms sparse_mixed_copy_projection
end
end MatroidBounds
