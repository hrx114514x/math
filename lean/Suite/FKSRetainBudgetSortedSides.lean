import Suite.FKSRetainBudgetSideProfiles

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 450000
set_option linter.unusedSectionVars false
variable {E : Type} [DecidableEq E]

theorem three_ranks_sorted (side : Finset E) (rank : E → ℕ) (h : side.card = 3) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ side = {a,b,c} ∧
      rank a ≤ rank b ∧ rank b ≤ rank c := by
  obtain ⟨a,b,c,hab,hac,hbc,H⟩ := Finset.card_eq_three.mp h
  by_cases X : rank a ≤ rank b
  · by_cases Y : rank b ≤ rank c
    · exact ⟨a,b,c,hab,hac,hbc,H,X,Y⟩
    · by_cases Z : rank a ≤ rank c
      · refine ⟨a,c,b,hac,hab,Ne.symm hbc,?_,Z,by omega⟩
        rw [H]
        ext x
        simp [or_comm,or_left_comm,or_assoc]
      · refine ⟨c,a,b,Ne.symm hac,Ne.symm hbc,hab,?_,by omega,X⟩
        rw [H]
        ext x
        simp [or_comm,or_left_comm,or_assoc]
  · by_cases Y : rank a ≤ rank c
    · refine ⟨b,a,c,Ne.symm hab,hbc,hac,?_,by omega,Y⟩
      rw [H]
      ext x
      simp [or_comm,or_left_comm,or_assoc]
    · by_cases Z : rank b ≤ rank c
      · refine ⟨b,c,a,hbc,Ne.symm hab,Ne.symm hac,?_,Z,by omega⟩
        rw [H]
        ext x
        simp [or_comm,or_left_comm,or_assoc]
      · refine ⟨c,b,a,Ne.symm hbc,Ne.symm hac,Ne.symm hab,?_,by omega,by omega⟩
        rw [H]
        ext x
        simp [or_comm,or_left_comm,or_assoc]

theorem real_sum_three (a b c : E) (f : E → ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∑ e ∈ ({a,b,c} : Finset E), f e) = f a+f b+f c := by
  rw [Finset.sum_insert (by simp [hab,hac]),Finset.sum_insert (by simp [hbc]),Finset.sum_singleton]
  ring

theorem nat_sum_three (a b c : E) (f : E → ℕ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∑ e ∈ ({a,b,c} : Finset E), f e) = f a+f b+f c := by
  rw [Finset.sum_insert (by simp [hab,hac]),Finset.sum_insert (by simp [hbc]),Finset.sum_singleton]
  omega

theorem exact_two_filter_pair (a b : E) (rank : E → ℕ) (hab : a ≠ b) :
    (({a,b} : Finset E).filter (fun g => rank g = 2)).card = pairTwoCount (rank a) (rank b) := by
  by_cases A : rank a = 2 <;> by_cases B : rank b = 2 <;> simp [Finset.filter_insert,Finset.filter_singleton,pairTwoCount,A,B,hab]

theorem exact_low_sum_pair (a b : E) (rank : E → ℕ) (hab : a ≠ b) :
    (∑ e ∈ ({a,b} : Finset E).filter (fun g => rank g ≤ 4), rank e) =
      lowPairUnits (rank a) (rank b) := by
  rw [Finset.sum_filter, Finset.sum_insert (by simp [hab]),Finset.sum_singleton]
  rfl

theorem exact_other_sum_pair (a b : E) (rank : E → ℕ) (hab : a ≠ b) :
    (∑ e ∈ ({a,b} : Finset E).filter (fun g => rank g ≠ 2), rank e) =
      pairOtherUnits (rank a) (rank b) := by
  classical
  rw [Finset.sum_filter, Finset.sum_insert (by simp [hab]),Finset.sum_singleton]
  unfold pairOtherUnits
  by_cases H₁ : rank a = 2 <;> by_cases H₂ : rank b = 2 <;> simp [H₁,H₂]

#print axioms three_ranks_sorted
#print axioms exact_two_filter_pair
#print axioms exact_low_sum_pair
#print axioms exact_other_sum_pair
end
end FKS
