import Suite.MatroidV22SparseFiniteChains
import Suite.MatroidV22SparseChainEvaluation

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E G : Type} [Fintype E] [Fintype G] [DecidableEq E] [DecidableEq G]

/-- Colorful Hall for a concrete finite face complex over F₂, proved
by an augmented carrier. The only remaining premise is the local
cycle-filling hypothesis, not a separate Hall theorem. -/
theorem sparse_finite_homological_hall
    (color : E→G) (valid : Finset E→Prop) (hEmpty : valid ∅)
    (hFill : ∀ A : Finset G,A.Nonempty →
      ∀ z∈sparseFaceSupport color valid A (A.card-1),
        sparseFaceBoundary z=0 → ∃ c∈sparseFaceSupport color valid A A.card,sparseFaceBoundary c=z) :
    ∃ S : Finset E,valid S ∧ S.image color=Finset.univ ∧
      S.card=Fintype.card G := by
  classical
  let chain := sparseFaceSupport color valid
  have hm (A B : Finset G) (hAB : A⊆B) (n : ℕ) : chain A n≤chain B n := by
    intro z hz T hT
    have h := hz T hT
    exact ⟨h.1,h.2.1,h.2.2.trans hAB⟩
  have hUnit : (sparseEmptyChain : SparseFaceChain E)∈chain ∅ 0 := by
    intro T h
    have hh : T=∅ := by
      by_contra he
      exact h (by simp [sparseEmptyChain,he])
    subst T
    exact ⟨hEmpty,Finset.card_empty,by simp⟩
  obtain ⟨lift,hLift0,hLift⟩ :=
    sparse_build_color_chain_carrier sparse_modtwo_chain_self_add chain hm sparseFaceBoundary
      sparseEmptyChain hUnit sparse_empty_chain_boundary hFill (Fintype.card G)
  have hEval := sparse_color_chain_carrier_eval chain sparseFaceBoundary (sparseColorEval color)
    sparseEmptyChain (sparse_color_eval_off_carrier color valid) (sparse_boundary_color_eval color valid)
    1 (sparse_empty_chain_eval color) lift hLift0 (Fintype.card G) hLift
  have hOne := hEval Finset.univ (by simp)
  have hValid := (hLift Finset.univ (by simp)).1
  apply Classical.byContradiction
  intro h
  have hZero : sparseColorEval color Finset.univ (lift Finset.univ)=0 := by
    unfold sparseColorEval
    apply Finset.sum_eq_zero
    intro S hS
    by_contra hNZ
    have he : S.image color=Finset.univ ∧ S.card=(Finset.univ : Finset G).card :=
      (Finset.mem_filter.mp hS).2
    exact h ⟨S,(hValid S hNZ).1,he.1,by simpa using he.2⟩
  have hNo : (1:ZMod 2)=0 := hOne.symm.trans hZero
  exact (by decide : (1:ZMod 2)≠0) hNo

#print axioms sparse_finite_homological_hall
end
end MatroidBounds
