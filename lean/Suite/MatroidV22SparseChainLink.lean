import Suite.MatroidV22SparseBoundarySquare

open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E : Type} [Fintype E] [DecidableEq E]

/-- The coefficient of a face in the cut is the coefficient of that
face joined with the prescribed face, unless they overlap. -/
def sparseChainCut (B : Finset E) (z : SparseFaceChain E) : SparseFaceChain E :=
  fun T => if Disjoint T B then z (T∪B) else 0

def sparseChainLift (B : Finset E) (z : SparseFaceChain E) : SparseFaceChain E :=
  fun T => if B⊆T then z (T\B) else 0

theorem sparse_cut_add (B : Finset E) (z w : SparseFaceChain E) :
    sparseChainCut B (z+w)=sparseChainCut B z+sparseChainCut B w := by
  funext T
  by_cases h : Disjoint T B <;> simp [sparseChainCut,h]

theorem sparse_cut_zero (B : Finset E) : sparseChainCut B (0:SparseFaceChain E)=0 := by
  funext T
  simp [sparseChainCut]

/-- Extracting the fixed-face component commutes with the augmented
boundary. In the overlap case all coface coefficients are zero. -/
theorem sparse_cut_boundary (B : Finset E) (z : SparseFaceChain E) :
    sparseChainCut B (sparseFaceBoundary z)=sparseFaceBoundary (sparseChainCut B z) := by
  classical
  funext T
  change (if Disjoint T B then ∑ e∈Finset.univ\(T∪B),z (insert e (T∪B)) else 0)
    =∑ e∈Finset.univ\T, sparseChainCut B z (insert e T)
  by_cases h : Disjoint T B
  · rw [if_pos h]
    have he : (Finset.univ : Finset E)\(T∪B)=(Finset.univ\T).filter (fun e => e∉B) := by
      ext e
      simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_union,Finset.mem_filter]
      tauto
    rw [he,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hE : e∈B
    · have hx : ¬Disjoint (insert e T) B := fun hd => (Finset.disjoint_left.mp hd)
        (Finset.mem_insert_self _ _) hE
      simp [sparseChainCut,hE,hx]
    · have hd : Disjoint (insert e T) B := by
        rw [Finset.disjoint_left]
        intro a ha hb
        rcases Finset.mem_insert.mp ha with rfl|ha
        · exact hE hb
        · exact (Finset.disjoint_left.mp h) ha hb
      have hx : insert e (T∪B)=(insert e T)∪B := by ext a; simp [or_assoc]
      rw [if_pos hE]
      unfold sparseChainCut
      rw [if_pos hd,hx]
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro a _
    have hh : ¬Disjoint (insert a T) B :=
      fun h' => h (Finset.disjoint_of_subset_left (Finset.subset_insert _ _) h')
    simp [sparseChainCut,hh]

theorem sparse_cut_lift (B : Finset E) (z : SparseFaceChain E)
    (hz : ∀ T,z T≠0 → Disjoint T B) :
    sparseChainCut B (sparseChainLift B z)=z := by
  classical
  funext T
  by_cases h : Disjoint T B
  · have he : (T∪B)\B=T := by
      ext e
      simp only [Finset.mem_sdiff,Finset.mem_union]
      constructor
      · exact fun hh => hh.1.resolve_right hh.2
      · exact fun he => ⟨Or.inl he,fun hb => (Finset.disjoint_left.mp h) he hb⟩
    simp [sparseChainCut,sparseChainLift,h,Finset.subset_union_right,he]
  · have he : z T=0 := by by_contra hc; exact h (hz T hc)
    simp [sparseChainCut,h,he]

/-- A cut is zero exactly when every face containing the fixed face
has zero coefficient. -/
theorem sparse_cut_zero_iff (B : Finset E) (z : SparseFaceChain E) :
    sparseChainCut B z=0 ↔ ∀ T,B⊆T → z T=0 := by
  classical
  constructor
  · intro h T hBT
    have hd : Disjoint (T\B) B := by
      rw [Finset.disjoint_left]
      exact fun e he hb => (Finset.mem_sdiff.mp he).2 hb
    have he : (T\B)∪B=T := Finset.sdiff_union_of_subset hBT
    have hh := congrFun h (T\B)
    simpa [sparseChainCut,hd,he] using hh
  · intro h
    funext T
    by_cases hd : Disjoint T B
    · simp [sparseChainCut,hd,h _ Finset.subset_union_right]
    · simp [sparseChainCut,hd]

#print axioms sparse_cut_boundary
#print axioms sparse_cut_lift
#print axioms sparse_cut_zero_iff
end
end MatroidBounds
