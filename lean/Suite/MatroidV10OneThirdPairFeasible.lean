import Suite.MatroidV10TwoPivotExchange
import Suite.MatroidV10MinimalCritical

namespace MatroidBounds
noncomputable section
set_option maxHeartbeats 0
variable {E C : Type} [DecidableEq E]

def realParallel (r : Finset E → ℕ) (a e : E) : Prop :=
  r {a} = 1 ∧ r {e} = 1 ∧ r {a,e} ≤ 1

/-- Exact legal simultaneous pair replacement for Part II's distinct
    projected labels, with arbitrary extra pivots removed. -/
theorem one_third_pair_replacement_feasible
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r)
    (S D : Finset E) (hS : commonRankIndependent r S)
    (e g : E) (he : e ∉ S) (hg : g ∉ S) (heg : e ≠ g)
    (hColors : ∀ c,
      r c (insert e (insert g S)) = r c S + 2 ∨
      (∃ a ∈ S, a ∈ D ∧ realParallel (r c) a e ∧ r c (insert g S) = r c S + 1) ∨
      (∃ b ∈ S, b ∈ D ∧ realParallel (r c) b g ∧ r c (insert e S) = r c S + 1) ∨
      (∃ a ∈ S, ∃ b ∈ S, a≠b ∧ a∈D ∧ b∈D ∧ realParallel (r c) a e ∧ realParallel (r c) b g)) :
    commonRankIndependent r (insert e (insert g (S \ D))) := by
  classical
  let T := insert e (insert g (S \ D))
  intro c
  have hES : e ∉ insert g S := by simp [heg,he]
  have hIndLe (U : Finset E) (hs : T ⊆ U) (h : r c U = U.card) : r c T = T.card :=
    independent_rank_subsets (r c) (hr.cardLe c) (hr.step c) U T hs h
  rcases hColors c with h | ⟨a,ha,haD,hpa,hgFree⟩ | ⟨b,hb,hbD,hpb,heFree⟩ | ⟨a,ha,b,hb,hab,haD,hbD,hpa,hpb⟩
  · apply hIndLe (insert e (insert g S))
      (Finset.insert_subset_insert _ (Finset.insert_subset_insert _ Finset.sdiff_subset))
    rw [h,Finset.card_insert_of_not_mem hES,Finset.card_insert_of_not_mem hg,hS c]
  · have h := parallel_replace_one_pivot_with_free_client (r c) (hr.mono c) (hr.submod c)
      S e g a he hg heg ha hpa (by simpa only [hS c] using hgFree)
    apply hIndLe _ _ h
    apply Finset.insert_subset_insert
    apply Finset.insert_subset_insert
    intro v hv
    have ⟨hs,hD⟩ := Finset.mem_sdiff.mp hv
    exact Finset.mem_erase.mpr ⟨fun h => hD (h.symm ▸ haD),hs⟩
  · have h := parallel_replace_one_pivot_with_free_client (r c) (hr.mono c) (hr.submod c)
      S g e b hg he (Ne.symm heg) hb hpb (by simpa only [hS c] using heFree)
    change r c (insert g (insert e (S.erase b))) = (insert g (insert e (S.erase b))).card at h
    rw [Finset.insert_comm g e] at h
    apply hIndLe _ _ h
    apply Finset.insert_subset_insert
    apply Finset.insert_subset_insert
    intro v hv
    have ⟨hs,hD⟩ := Finset.mem_sdiff.mp hv
    exact Finset.mem_erase.mpr ⟨fun h => hD (h.symm ▸ hbD),hs⟩
  · have h := parallel_replace_two_pivots (r c) (hr.mono c) (hr.submod c) S e g a b
      (hS c) he hg heg ha hb hab hpa hpb
    apply hIndLe _ _ h
    apply Finset.insert_subset_insert
    apply Finset.insert_subset_insert
    intro v hv
    have ⟨hs,hD⟩ := Finset.mem_sdiff.mp hv
    exact Finset.mem_erase.mpr ⟨fun h => hD (h.symm ▸ hbD),
      Finset.mem_erase.mpr ⟨fun h => hD (h.symm ▸ haD),hs⟩⟩

#print axioms one_third_pair_replacement_feasible
end
end MatroidBounds
