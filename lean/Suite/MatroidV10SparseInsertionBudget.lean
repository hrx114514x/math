import Suite.MatroidTightExceptionBudget
open scoped BigOperators
namespace MatroidBounds
section
variable {E : Type} [DecidableEq E]

/-- The deletion and clipping step of exact_sparse Lemma 2. It uses actual
finite candidate filters and residual weights. -/
theorem sparse_insertion_candidate_threshold
    (A removed : Finset E) (z z' : E → ℝ) (k : ℝ) (hk : 10^10 ≤ k)
    (hLarge : k-8*(k/1000) ≤ rankLoad z A)
    (hRemoved : rankLoad z (A∩removed) ≤ 4*k/5)
    (hLoss : (∑ e ∈ A\removed, (z e-z' e)) ≤ 2*(k/1000)) :
    2*(1+9*(k/1000)+k/1000) ≤ rankLoad z' (A\removed) := by
  have hSplit : rankLoad z (A\removed) + rankLoad z (A∩removed) = rankLoad z A := by
    unfold rankLoad
    have h := Finset.sum_sdiff (f := z) (show A∩removed ⊆ A from Finset.inter_subset_left)
    simpa [Finset.sdiff_inter_self_right] using h
  rw [Finset.sum_sub_distrib] at hLoss
  change rankLoad z (A\removed)-rankLoad z' (A\removed) ≤ _ at hLoss
  linarith only [hSplit,hLoss,hLarge,hRemoved,hk]

/-- Off-group cross edges in Lemma 2 have at most the available contact
mass, namely 9h; the known in-group contact uses the remaining capacity. -/
theorem sparse_insertion_cross_neighbor_bound
    (A N cross : Finset E) (z : E → ℝ) (k : ℝ)
    (hz : ∀ e, 0 ≤ z e)
    (hIn : k-9*(k/1000) ≤ rankLoad z (N∩A))
    (hCap : rankLoad z N ≤ k) (hCross : cross ⊆ N\A) :
    rankLoad z cross ≤ 9*(k/1000) := by
  have hX : rankLoad z cross ≤ rankLoad z (N\A) :=
    Finset.sum_le_sum_of_subset_of_nonneg hCross (fun e _ _ => hz e)
  have hSplit : rankLoad z (N\A) + rankLoad z (N∩A) = rankLoad z N := by
    unfold rankLoad
    have h := Finset.sum_sdiff (f := z) (show N∩A ⊆ N from Finset.inter_subset_left)
    simpa [Finset.sdiff_inter_self_right] using h
  linarith

#print axioms sparse_insertion_candidate_threshold
#print axioms sparse_insertion_cross_neighbor_bound
end
end MatroidBounds
