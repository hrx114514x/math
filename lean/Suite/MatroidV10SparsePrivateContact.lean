import Suite.MatroidTightExceptionBudget
open scoped BigOperators
namespace MatroidBounds
section
variable {E C : Type} [DecidableEq E]

/-- From pairwise meetings in the shrunk contraction, discard the exceptional
slots: their aggregate retained mass is at most the number of exceptional colours. -/
theorem sparse_private_contact_from_exception_count
    (H N : Finset E) (exception : Finset C) (slot : C → Finset E)
    (z : E → ℝ) (hz : ∀ e, 0 ≤ z e)
    (hCover : ∀ e ∈ H, e ∈ N ∨ ∃ c ∈ exception, e ∈ slot c)
    (hCap : ∀ c ∈ exception, rankLoad z (H ∩ slot c) ≤ 1) :
    rankLoad z H - (exception.card : ℝ) ≤ rankLoad z (H ∩ N) := by
  classical
  have hSub : H ⊆ (H ∩ N) ∪ exception.biUnion (fun c => H ∩ slot c) := by
    intro e he
    rcases hCover e he with h | ⟨c,hc,hs⟩
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨he,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c,hc,Finset.mem_inter.mpr ⟨he,hs⟩⟩)
  have hA : rankLoad z H ≤ rankLoad z ((H ∩ N) ∪ exception.biUnion (fun c => H ∩ slot c)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hSub (fun e _ _ => hz e)
  have hB : rankLoad z ((H ∩ N) ∪ exception.biUnion (fun c => H ∩ slot c)) ≤
      rankLoad z (H ∩ N) + rankLoad z (exception.biUnion (fun c => H ∩ slot c)) :=
    rank_load_union_le z hz _ _
  have hC : rankLoad z (exception.biUnion (fun c => H ∩ slot c)) ≤ (exception.card : ℝ) := by
    refine (rank_load_biUnion_le z hz exception _).trans ?_
    simpa using (Finset.sum_le_sum hCap :
      (∑ c ∈ exception,rankLoad z (H ∩ slot c)) ≤ ∑ _c ∈ exception, (1:ℝ))
  linarith

#print axioms sparse_private_contact_from_exception_count
end
end MatroidBounds
