import Suite.FKSRetainBudgetSortedSides
import Suite.FKSRetainBudgetSideTriples
import Suite.FKSGroupComponentExceptional

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 450000
set_option linter.unusedSectionVars false
variable {E : Type} [DecidableEq E]

theorem exact_two_filter_three (a b c : E) (rank : E → ℕ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (({a,b,c} : Finset E).filter (fun g => rank g = 2)).card =
      pairTwoCount (rank a) (rank b) + if rank c = 2 then 1 else 0 := by
  by_cases A : rank a = 2 <;> by_cases B : rank b = 2 <;> by_cases C : rank c = 2 <;>
    simp [Finset.filter_insert,Finset.filter_singleton,pairTwoCount,A,B,C,hab,hac,hbc]

theorem exact_low_sum_three (a b c : E) (rank : E → ℕ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∑ e ∈ ({a,b,c} : Finset E).filter (fun g => rank g ≤ 4), rank e) =
      lowTripleUnits (rank a) (rank b) (rank c) := by
  rw [Finset.sum_filter, nat_sum_three _ _ _ _ hab hac hbc]
  rfl

theorem exact_other_sum_three (a b c : E) (rank : E → ℕ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∑ e ∈ ({a,b,c} : Finset E).filter (fun g => rank g ≠ 2), rank e) =
      tripleOtherUnits (rank a) (rank b) (rank c) := by
  classical
  rw [Finset.sum_filter, nat_sum_three _ _ _ _ hab hac hbc]
  unfold tripleOtherUnits pairOtherUnits
  by_cases A : rank a = 2 <;> by_cases B : rank b = 2 <;> by_cases C : rank c = 2 <;>
    simp [A,B,C]

theorem rankList222_of_three {V : Type} [DecidableEq V] (ed : E → Finset V)
    (a b c : E) (ha : (ed a).card = 2) (hb : (ed b).card = 2) (hc : (ed c).card = 2) :
    rankList222 ed {a,b,c} := by
  intro e he
  rcases (by simpa using he : e=a ∨ e=b ∨ e=c) with rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc

theorem rankList223_of_three {V : Type} [DecidableEq V] (ed : E → Finset V)
    (a b c : E) (ha : (ed a).card = 2) (hb : (ed b).card = 2) (hc : (ed c).card = 3) :
    rankList223 ed {a,b,c} := by
  refine ⟨c,by simp,hc,?_⟩
  intro e he hne
  rcases (by simpa [hne] using he : e=a ∨ e=b) with rfl | rfl
  · exact ha
  · exact hb

#print axioms exact_two_filter_three
#print axioms exact_low_sum_three
#print axioms exact_other_sum_three
end
end FKS
