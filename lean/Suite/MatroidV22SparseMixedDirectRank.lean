import Suite.MatroidV10SparseTransversalBranch

open scoped BigOperators
namespace MatroidBounds
noncomputable section
set_option linter.unusedSectionVars false
variable {E C B : Type} [DecidableEq E] [Fintype B] [DecidableEq B]

/-- Direct-sum rank assembled from all summands, including those unused by
the particular test set. -/
def sparseDirectRank (part : C → E → B) (r : C × B → Finset E → ℕ) (c : C) (S : Finset E) : ℕ :=
  ∑ b : B, r (c,b) (S.filter (fun e => part c e=b))

theorem sparse_direct_rank_axioms
    (part : C → E → B) (r : C × B → Finset E → ℕ) (hr : FiniteRankAxioms r) :
    FiniteRankAxioms (sparseDirectRank part r) := by
  classical
  constructor
  · intro c
    simp [sparseDirectRank,hr.zero]
  · intro c S
    unfold sparseDirectRank
    apply (Finset.sum_le_sum (fun b _ => hr.cardLe (c,b) _)).trans
    simpa using (Finset.sum_card_fiberwise_eq_card_filter S (Finset.univ : Finset B) (part c)).le
  · intro c e
    unfold sparseDirectRank
    calc
      (∑ b : B, r (c,b) (({e} : Finset E).filter (fun f => part c f=b))) =
        ∑ b : B, if part c e=b then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro b _
          by_cases h : part c e=b
          · rw [show ({e} : Finset E).filter (fun f => part c f=b)={e} by ext f; simp only [Finset.mem_filter,Finset.mem_singleton]; exact ⟨And.left,fun hf => ⟨hf,hf.symm ▸ h⟩⟩, if_pos h, hr.singleton]
          · rw [show ({e} : Finset E).filter (fun f => part c f=b)=∅ by ext f; simp only [Finset.mem_filter,Finset.mem_singleton,Finset.not_mem_empty,iff_false]; exact fun hh => h (hh.1 ▸ hh.2), if_neg h, hr.zero]
      _ = 1 := by simp
  · intro c A B h
    exact Finset.sum_le_sum (fun b _ => hr.mono (c,b) (Finset.filter_subset_filter _ h))
  · intro c A B
    unfold sparseDirectRank
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro b _
    have hu : (A∪B).filter (fun e => part c e=b) =
        A.filter (fun e => part c e=b) ∪ B.filter (fun e => part c e=b) := by
      ext e; simp only [Finset.mem_filter,Finset.mem_union]; tauto
    have hi : (A∩B).filter (fun e => part c e=b) =
        A.filter (fun e => part c e=b) ∩ B.filter (fun e => part c e=b) := by
      ext e; simp only [Finset.mem_filter,Finset.mem_inter]; tauto
    rw [hu,hi]
    exact hr.submod (c,b) _ _

theorem sparse_direct_rank_independent_iff
    (part : C → E → B) (r : C × B → Finset E → ℕ) (hr : FiniteRankAxioms r)
    (c : C) (S : Finset E) :
    sparseDirectRank part r c S=S.card ↔
      ∀ b, r (c,b) (S.filter (fun e => part c e=b))=(S.filter (fun e => part c e=b)).card := by
  classical
  have hCard : (∑ b : B,(S.filter (fun e => part c e=b)).card)=S.card := by
    simpa using Finset.sum_card_fiberwise_eq_card_filter S (Finset.univ : Finset B) (part c)
  unfold sparseDirectRank
  rw [← hCard]
  constructor
  · intro h b
    have hLe := fun a => hr.cardLe (c,a) (S.filter (fun e => part c e=a))
    apply le_antisymm (hLe b)
    apply Nat.le_of_not_gt
    intro hLt
    have hSum := Finset.sum_lt_sum (fun a _ => hLe a) ⟨b,Finset.mem_univ _,hLt⟩
    omega
  · intro h
    exact Finset.sum_congr rfl (fun b _ => h b)

theorem sparse_direct_volume_partition (part : E → B) (w : E → ℝ) (S : Finset E) :
    (∑ b : B,rankLoad w (S.filter (fun e => part e=b)))=rankLoad w S := by
  classical
  unfold rankLoad
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

#print axioms sparse_direct_rank_axioms
#print axioms sparse_direct_rank_independent_iff
#print axioms sparse_direct_volume_partition
end
end MatroidBounds
