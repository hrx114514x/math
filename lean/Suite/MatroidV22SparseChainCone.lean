import Suite.MatroidV22SparseBoundarySquare

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E : Type} [Fintype E] [DecidableEq E]

def sparseChainCone (a : E) (z : SparseFaceChain E) : SparseFaceChain E :=
  fun S => if a∈S then z (S.erase a) else 0

/-- Explicit contraction of the augmented face-chain complex. -/
theorem sparse_cone_boundary_id (a : E) (z : SparseFaceChain E) :
    sparseFaceBoundary (sparseChainCone a z) +
      sparseChainCone a (sparseFaceBoundary z)=z := by
  classical
  funext S
  change (∑ e∈Finset.univ\S,sparseChainCone a z (insert e S))+
    (if a∈S then ∑ e∈Finset.univ\S.erase a,z (insert e (S.erase a)) else 0)=z S
  by_cases ha : a∈S
  · rw [if_pos ha]
    have hEq : (Finset.univ : Finset E)\S.erase a=insert a (Finset.univ\S) := by
      ext e
      simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_erase,Finset.mem_insert]
      by_cases h : e=a
      · subst e; simp
      · simp [h]
    have hNot : a∉(Finset.univ : Finset E)\S := by simp [ha]
    rw [hEq,Finset.sum_insert hNot,Finset.insert_erase ha]
    have hSum : (∑ e∈Finset.univ\S,sparseChainCone a z (insert e S)) =
        ∑ e∈Finset.univ\S,z (insert e (S.erase a)) := by
      apply Finset.sum_congr rfl
      intro e he
      have he' : e≠a := fun h => (Finset.mem_sdiff.mp he).2 (h.symm ▸ ha)
      have hE : (insert e S).erase a=insert e (S.erase a) := by
        ext v
        by_cases hv : v=e
        · subst v; simp [he']
        · simp [hv]
      simp [sparseChainCone,ha,hE]
    rw [hSum]
    have hh := sparse_zmod_two_self_add (∑ e∈Finset.univ\S,z (insert e (S.erase a)))
    rw [show (∑ e∈Finset.univ\S,z (insert e (S.erase a)))+
        (z S+∑ e∈Finset.univ\S,z (insert e (S.erase a)))=
        z S+((∑ e∈Finset.univ\S,z (insert e (S.erase a)))+
          ∑ e∈Finset.univ\S,z (insert e (S.erase a))) by ac_rfl,hh,add_zero]
  · rw [if_neg ha,add_zero]
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,ha⟩)]
    · simp [sparseChainCone,Finset.erase_insert ha]
    · intro e he hne
      have hNot : a∉insert e S := by simp [Ne.symm hne,ha]
      simp [sparseChainCone,hNot]

/-- A literal cone has no nonboundary cycle in any augmented degree. -/
theorem sparse_cone_no_obstruction (valid : Finset E→Prop) (a : E)
    (hCone : ∀ S,valid S → valid (insert a S))
    (n : ℕ) (z : SparseFaceChain E) :
    ¬sparseUnfilledCycle valid n z := by
  classical
  intro h
  obtain ⟨hz,hz0,hn⟩ := h
  have hSupp (S : Finset E) (hS : sparseChainCone a z S≠0) : valid S ∧ S.card=n+1 := by
    have ha : a∈S := by by_contra h; simp [sparseChainCone,h] at hS
    have hs : z (S.erase a)≠0 := by simpa [sparseChainCone,ha] using hS
    have hh := hz _ hs
    have hN := hh.2
    have hCard : S.card=n+1 := by
      rw [Finset.card_erase_of_mem ha] at hN
      have hp : 0<S.card := Finset.card_pos.mpr ⟨a,ha⟩
      omega
    exact ⟨by simpa only [Finset.insert_erase ha] using hCone _ hh.1,hCard⟩
  have hId := sparse_cone_boundary_id a z
  rw [hz0] at hId
  have hZero : sparseChainCone a (0:SparseFaceChain E)=0 := by funext S; simp [sparseChainCone]
  rw [hZero,add_zero] at hId
  exact hn _ hSupp hId

#print axioms sparse_cone_boundary_id
#print axioms sparse_cone_no_obstruction
end
end MatroidBounds
