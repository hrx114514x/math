import Suite.MatroidV10ClosureSlots
import Suite.MatroidV10ParallelDistinct

namespace MatroidBounds
variable {E : Type} [DecidableEq E]

theorem rank_achieved_by_independent_subset
    (r : Finset E → ℕ) (hzero : r ∅ = 0)
    (hmono : ∀ ⦃X Y⦄, X ⊆ Y → r X ≤ r Y)
    (hsubmod : ∀ X Y, r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y)
    (hstep : ∀ X e, r (insert e X) ≤ r X + 1) (S : Finset E) :
    ∃ B ⊆ S, r B = B.card ∧ r B = r S := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,Finset.Subset.rfl,by simpa using hzero,rfl⟩
  | @insert e S he ih =>
    obtain ⟨B,hB,hI,hR⟩ := ih
    by_cases hStable : r (insert e S) = r S
    · exact ⟨B,hB.trans (Finset.subset_insert _ _),hI,hR.trans hStable.symm⟩
    have hIncrease : r (insert e S) = r S + 1 := by
      have h₁ := hmono (Finset.subset_insert e S)
      have h₂ := hstep S e
      omega
    have hNew : r (insert e B) = r (insert e S) := by
      have hEq := rank_union_closure_eq r hmono hsubmod B S {e} hB hR.symm
      have hu (X : Finset E) : X ∪ ({e} : Finset E) = insert e X := by
        ext a
        simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
        tauto
      rw [hu,hu] at hEq
      exact hEq.symm
    refine ⟨insert e B,Finset.insert_subset_insert e hB,?_,hNew⟩
    rw [Finset.card_insert_of_not_mem (fun a => he (hB a)),hNew,hIncrease,← hR,hI]

/-- Rank is determined by its independent sets, not just by inequalities
    at the actual fractional vector. -/
theorem rank_eq_of_same_independence
    (r s : Finset E → ℕ) (hr0 : r ∅ = 0) (hs0 : s ∅ = 0)
    (hrm : ∀ ⦃X Y⦄, X ⊆ Y → r X ≤ r Y) (hsm : ∀ ⦃X Y⦄, X ⊆ Y → s X ≤ s Y)
    (hrs : ∀ X Y, r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y)
    (hss : ∀ X Y, s (X ∪ Y) + s (X ∩ Y) ≤ s X + s Y)
    (hr1 : ∀ X e, r (insert e X) ≤ r X + 1) (hs1 : ∀ X e, s (insert e X) ≤ s X + 1)
    (hEq : ∀ B, r B = B.card ↔ s B = B.card) :
    r = s := by
  funext X
  apply Nat.le_antisymm
  · obtain ⟨B,hB,hI,hR⟩ := rank_achieved_by_independent_subset r hr0 hrm hrs hr1 X
    calc r X = r B := hR.symm
         _ = s B := hI.trans ((hEq B).1 hI).symm
         _ ≤ s X := hsm hB
  · obtain ⟨B,hB,hI,hR⟩ := rank_achieved_by_independent_subset s hs0 hsm hss hs1 X
    calc s X = s B := hR.symm
         _ = r B := hI.trans ((hEq B).2 hI).symm
         _ ≤ r X := hrm hB

#print axioms rank_achieved_by_independent_subset
#print axioms rank_eq_of_same_independence
end MatroidBounds
