import Suite.MatroidV22SparseContractDirectSum

namespace MatroidBounds
open scoped BigOperators
noncomputable section
variable {E : Type} [DecidableEq E]

/-- Nested contractions in the original model are exactly contraction
by the union, including when the base set is only a rank witness. -/
theorem sparse_nested_contraction_rank
    (r : Finset E→ℕ) (hm : ∀ ⦃A B⦄,A⊆B → r A≤r B) (P L S : Finset E) :
    finiteContractRank (finiteContractRank r P) L S = finiteContractRank r (P∪L) S := by
  unfold finiteContractRank
  have h1 : r P≤r (L∪P) := hm Finset.subset_union_right
  have h2 : r (L∪P)≤r ((S∪L)∪P) :=
    hm (Finset.union_subset_union Finset.subset_union_right Finset.Subset.rfl)
  have he₁ : (S∪L)∪P=S∪(P∪L) := by ac_rfl
  have he₂ : L∪P=P∪L := Finset.union_comm _ _
  simp only [he₁,he₂] at h1 h2 ⊢
  omega

#print axioms sparse_nested_contraction_rank
end
end MatroidBounds
