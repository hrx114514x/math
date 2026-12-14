import Suite.MatroidV10ParallelDistinct

namespace MatroidBounds
noncomputable section
set_option maxHeartbeats 0
variable {E : Type} [DecidableEq E]

/-- Within one color, two clients with distinct parallel blocking
    pivots may replace those two pivots at once. -/
theorem parallel_replace_two_pivots
    (r : Finset E → ℕ)
    (hm : ∀ ⦃X Y⦄, X ⊆ Y → r X ≤ r Y)
    (hs : ∀ X Y, r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y)
    (S : Finset E) (e g a b : E) (hS : r S = S.card)
    (he : e ∉ S) (hg : g ∉ S) (heg : e ≠ g)
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hpa : r {a} = 1 ∧ r {e} = 1 ∧ r {a,e} ≤ 1)
    (hpb : r {b} = 1 ∧ r {g} = 1 ∧ r {b,g} ≤ 1) :
    let T := insert e (insert g ((S.erase a).erase b))
    r T = T.card := by
  classical
  dsimp only
  let A := (S.erase a).erase b
  have hA : A ⊆ S := (Finset.erase_subset b _).trans (Finset.erase_subset a _)
  have hae : a ∉ insert b A := by
    simp [A,hab]
  have hbe : b ∉ A := Finset.not_mem_erase _ _
  have heA : e ∉ insert g A := by simp [heg,show e ∉ A from fun h => he (hA h)]
  have hgA : g ∉ A := fun h => hg (hA h)
  have hBS : insert b A = S.erase a := Finset.insert_erase (Finset.mem_erase.mpr ⟨Ne.symm hab,hb⟩)
  have hSa : insert a (insert b A) = S := by rw [hBS,Finset.insert_erase ha]
  have hRank : r (insert e (insert g A)) = r S := by
    rw [← parallel_insert_rank_eq r hm hs a e hpa.1 hpa.2.1 hpa.2.2 (insert g A)]
    rw [Finset.insert_comm a g]
    rw [← parallel_insert_rank_eq r hm hs b g hpb.1 hpb.2.1 hpb.2.2 (insert a A)]
    rw [Finset.insert_comm b a,hSa]
  have hCard : (insert e (insert g A)).card = S.card := by
    rw [← hSa,Finset.card_insert_of_not_mem hae,Finset.card_insert_of_not_mem hbe,
      Finset.card_insert_of_not_mem heA,Finset.card_insert_of_not_mem hgA]
  exact hRank.trans (hS.trans hCard.symm)

/-- One parallel blocker and an unblocked second client permit a mixed
    pair replacement; the swapped rank is literally equal. -/
theorem parallel_replace_one_pivot_with_free_client
    (r : Finset E → ℕ)
    (hm : ∀ ⦃X Y⦄, X ⊆ Y → r X ≤ r Y)
    (hs : ∀ X Y, r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y)
    (S : Finset E) (e g a : E)
    (he : e ∉ S) (hg : g ∉ S) (heg : e ≠ g)
    (ha : a ∈ S)
    (hpa : r {a} = 1 ∧ r {e} = 1 ∧ r {a,e} ≤ 1)
    (hFree : r (insert g S) = S.card+1) :
    let T := insert e (insert g (S.erase a))
    r T = T.card := by
  classical
  dsimp only
  let A := S.erase a
  have hA := Finset.erase_subset a S
  have hI : insert a A = S := Finset.insert_erase ha
  have hN : a ∉ A := Finset.not_mem_erase _ _
  have hCard0 : A.card+1 = S.card := by rw [← Finset.card_insert_of_not_mem hN,hI]
  have heA : e ∉ insert g A := by simp [heg,show e ∉ A from fun h => he (hA h)]
  have hgA : g ∉ A := fun h => hg (hA h)
  have hCard : (insert e (insert g A)).card = S.card+1 := by
    rw [Finset.card_insert_of_not_mem heA,Finset.card_insert_of_not_mem hgA,hCard0]
  have hRank : r (insert e (insert g A)) = r (insert g S) := by
    rw [← parallel_insert_rank_eq r hm hs a e hpa.1 hpa.2.1 hpa.2.2 (insert g A),
      Finset.insert_comm a g,hI]
  exact hRank.trans (hFree.trans hCard.symm)

#print axioms parallel_replace_two_pivots
#print axioms parallel_replace_one_pivot_with_free_client
end
end MatroidBounds
