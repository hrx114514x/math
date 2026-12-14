import Suite.MatroidV10OneThirdPairFeasible

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E C : Type} [DecidableEq E]

/-- Every blocker pivot needs to be removed only once. -/
theorem one_third_single_insertion_price
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r)
    (S D : Finset E) (hS : commonRankIndependent r S) (hD : D ⊆ S)
    (q : E → ℝ) (e : E) (he : e ∉ S)
    (hopt : ∀ T : Finset E, commonRankIndependent r T → rankLoad q T ≤ rankLoad q S)
    (hColors : ∀ c, r c (insert e S) = r c S+1 ∨
      ∃ p ∈ D, realParallel (r c) p e) :
    q e ≤ rankLoad q D := by
  classical
  let T := insert e (S \ D)
  have hInd c : r c T = T.card := by
    rcases hColors c with h | ⟨p,hp,hPar⟩
    · apply independent_rank_subsets (r c) (hr.cardLe c) (hr.step c) (insert e S) T
        (Finset.insert_subset_insert _ Finset.sdiff_subset)
      rw [h,Finset.card_insert_of_not_mem he,hS c]
    · let A := S.erase p
      have hSp : insert p A = S := Finset.insert_erase (hD hp)
      have hNp : p ∉ A := Finset.not_mem_erase _ _
      have hNe : e ∉ A := fun h => he (Finset.erase_subset p S h)
      have hR : r c (insert e A) = (insert e A).card := by
        rw [← parallel_insert_rank_eq (r c) (hr.mono c) (hr.submod c) p e
          hPar.1 hPar.2.1 hPar.2.2 A,hSp,hS c,← hSp,
          Finset.card_insert_of_not_mem hNp,Finset.card_insert_of_not_mem hNe]
      have hSub : S \ D ⊆ A := by
        intro v hv
        have ⟨hvS,hvD⟩ := Finset.mem_sdiff.mp hv
        exact Finset.mem_erase.mpr ⟨fun h => hvD (h.symm ▸ hp),hvS⟩
      exact independent_rank_subsets (r c) (hr.cardLe c) (hr.step c) _ _
        (Finset.insert_subset_insert e hSub) hR
  have hWeight : rankLoad q T = q e + rankLoad q (S \ D) :=
    Finset.sum_insert (fun h => he (Finset.sdiff_subset h))
  have hSum : rankLoad q (S \ D) + rankLoad q D = rankLoad q S := Finset.sum_sdiff hD
  have hd := hopt _ hInd
  linarith only [hd,hWeight,hSum]

/-- Exact equality case in the two-blocker half-price rule: a positive
    excluded client with both prices at most its half-price can only have
    two distinct half-price pivots. -/
theorem one_third_two_blocker_halfprice
    (r : C → Finset E → ℕ) (hr : FiniteRankAxioms r)
    (S : Finset E) (hS : commonRankIndependent r S)
    (q : E → ℝ) (e a b : E) (he : e ∉ S) (hqe : 0 < q e)
    (ha : a ∈ S) (hb : b ∈ S) (hqa : q a ≤ q e/2) (hqb : q b ≤ q e/2)
    (hopt : ∀ T : Finset E, commonRankIndependent r T → rankLoad q T ≤ rankLoad q S)
    (hColors : ∀ c, r c (insert e S) = r c S+1 ∨
      realParallel (r c) a e ∨ realParallel (r c) b e) :
    a ≠ b ∧ q a = q e/2 ∧ q b = q e/2 := by
  classical
  have hD : ({a,b} : Finset E) ⊆ S := Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  have hPrice := one_third_single_insertion_price r hr S {a,b} hS hD q e he hopt (by
    intro c
    rcases hColors c with h | h | h
    · exact Or.inl h
    · exact Or.inr ⟨a,Finset.mem_insert_self _ _,h⟩
    · exact Or.inr ⟨b,Finset.mem_insert_of_mem (Finset.mem_singleton_self _),h⟩)
  have hab : a ≠ b := by
    intro h
    subst b
    simp [rankLoad] at hPrice
    linarith only [hPrice,hqa,hqe]
  have hSum : rankLoad q {a,b} = q a+q b := by
    unfold rankLoad
    rw [Finset.sum_insert (by simpa using hab),Finset.sum_singleton]
  rw [hSum] at hPrice
  exact ⟨hab,by linarith only [hPrice,hqa,hqb],by linarith only [hPrice,hqa,hqb]⟩

#print axioms one_third_single_insertion_price
#print axioms one_third_two_blocker_halfprice
end
end MatroidBounds
