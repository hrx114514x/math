import Suite.MatroidV10SparseRepresentativeCover
open scoped BigOperators
namespace MatroidBounds
section
variable {D : Type} [DecidableEq D]

/-- Greedy independence bound for the conflict graph of directional
derivatives, entirely finite and not relying on a selection axiom. -/
theorem private_direction_graph_packing
    (U : Finset D) (neighbor : D → Finset D) (d : ℕ)
    (hSym : ∀ e f, e∈neighbor f ↔ f∈neighbor e)
    (hDeg : ∀ e∈U,(neighbor e).card≤d) :
    ∃ S⊆U, (∀ e∈S,∀ f∈S,e≠f → e∉neighbor f) ∧ U.card≤(1+d)*S.card := by
  classical
  revert hDeg
  refine Finset.strongInductionOn U ?_
  intro U ih hDeg
  by_cases h0 : U.Nonempty
  · obtain ⟨e,he⟩ := h0
    let drop := insert e (neighbor e)
    let T := U\drop
    have hSub : T⊆U := Finset.sdiff_subset
    have hSsub : T⊂U := Finset.ssubset_iff_subset_ne.mpr ⟨hSub,fun h => by
      have heT : e∈T := h.symm ▸ he
      exact (Finset.mem_sdiff.mp heT).2 (Finset.mem_insert_self _ _)⟩
    obtain ⟨S,hS,hInd,hCnt⟩ := ih T hSsub (fun f hf => hDeg f (hSub hf))
    have hNot : e∉S := fun hs => (Finset.mem_sdiff.mp (hS hs)).2 (Finset.mem_insert_self _ _)
    refine ⟨insert e S,Finset.insert_subset he (hS.trans hSub),?_,?_⟩
    · intro a ha b hb hab
      have ha' := Finset.mem_insert.mp ha
      have hb' := Finset.mem_insert.mp hb
      rcases ha' with hae|ha
      · subst a
        rcases hb' with hbe|hb
        · subst b
          exact False.elim (hab rfl)
        · exact fun h => (Finset.mem_sdiff.mp (hS hb)).2
            (Finset.mem_insert_of_mem ((hSym e b).mp h))
      · rcases hb' with hbe|hb
        · subst b
          exact fun h => (Finset.mem_sdiff.mp (hS ha)).2 (Finset.mem_insert_of_mem h)
        · exact hInd a ha b hb hab
    · have hDrop : drop.card≤1+d :=
        (Finset.card_insert_le _ _).trans (by have h := hDeg e he; omega)
      have hDiff : T.card+(U∩drop).card=U.card := by
        have hEq : U\(U∩drop)=T := by
          ext a
          simp only [T,Finset.mem_sdiff,Finset.mem_inter]
          tauto
        rw [← hEq]
        exact Finset.card_sdiff_add_card_eq_card Finset.inter_subset_left
      have hUnder := Finset.card_le_card (show U∩drop⊆drop from Finset.inter_subset_right)
      rw [Finset.card_insert_of_not_mem hNot,Nat.mul_add,Nat.mul_one]
      omega
  · have hu := Finset.not_nonempty_iff_eq_empty.mp h0
    exact ⟨∅,by simp,by simp [hu]⟩

#print axioms private_direction_graph_packing
end
end MatroidBounds
