import Suite.MatroidV22SparseFiniteChains
import Suite.MatroidV22SparseModTwoPairs

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {E : Type} [Fintype E] [DecidableEq E]

theorem sparse_zmod_two_self_add (x : ZMod 2) : x+x=0 := by
  rw [← two_mul,show (2:ZMod 2)=0 by decide,zero_mul]

/-- Literal finite boundary computation: every pair of new vertices
appears twice, and hence the augmented boundary squares to zero. -/
theorem sparse_face_boundary_square (z : SparseFaceChain E) :
    sparseFaceBoundary (sparseFaceBoundary z)=0 := by
  classical
  funext S
  let W := (Finset.univ : Finset E)\S
  change (∑ a∈W,∑ b∈Finset.univ\insert a S,z (insert b (insert a S)))=0
  have hEq (a : E) : (Finset.univ : Finset E)\insert a S=W.erase a := by
    ext b
    simp only [W,Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_erase]
    tauto
  simp_rw [hEq]
  apply sparse_mod_two_symmetric_pairs sparse_zmod_two_self_add
  intro a b
  congr 1
  ext c
  simp only [Finset.mem_insert]
  tauto

theorem sparse_boundary_support {G : Type} [DecidableEq G]
    (valid : Finset E→Prop) (hDown : ∀ A B,A⊆B → valid B → valid A)
    (color : E→G) (A : Finset G) (n : ℕ)
    (z : SparseFaceChain E) (hz : z∈sparseFaceSupport color valid A (n+1)) :
    sparseFaceBoundary z∈sparseFaceSupport color valid A n := by
  classical
  intro T hT
  have hNZ : ∃ e∈(Finset.univ : Finset E)\T,z (insert e T)≠0 := by
    apply Classical.byContradiction
    intro h
    push_neg at h
    exact hT (Finset.sum_eq_zero h)
  obtain ⟨e,he,hNZ⟩ := hNZ
  have hh := hz _ hNZ
  have he' := (Finset.mem_sdiff.mp he).2
  refine ⟨hDown T _ (Finset.subset_insert _ _) hh.1,?_,?_⟩
  · have h := hh.2.1
    rw [Finset.card_insert_of_not_mem he'] at h
    omega
  · exact (Finset.image_subset_image (Finset.subset_insert _ _)).trans hh.2.2

/-- Turn a generic failure of a universal filling proposition into
an actual witnessed nonboundary cycle. -/
def sparseUnfilledCycle (valid : Finset E→Prop) (n : ℕ) (z : SparseFaceChain E) : Prop :=
  (∀ T,z T≠0 → valid T ∧ T.card=n) ∧ sparseFaceBoundary z=0 ∧
    ∀ w : SparseFaceChain E,
      (∀ T,w T≠0 → valid T ∧ T.card=n+1) → sparseFaceBoundary w≠z

#print axioms sparse_face_boundary_square
#print axioms sparse_boundary_support
end
end MatroidBounds
