import Suite.PrattV40QuantitativeMultiAssignmentBudget
import Suite.PrattV40QuantitativeTargetGridFintype

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators
noncomputable section

abbrev SourceEarlierAssignments (T : ℕ → Finset ℕ) (i : ℕ) := ∀ j : Fin i, TargetDigitGrid (T j.val)

abbrev SourceBadPivotAssignments (L : Finset ℕ) (T : ℕ → Finset ℕ) (i : ℕ) :=
  Pratt.PrattFKLState L × SourceEarlierAssignments T i

theorem source_earlier_assignment_card (T : ℕ → Finset ℕ) (i : ℕ) :
    Fintype.card (SourceEarlierAssignments T i) =
      ∏ j ∈ Finset.range i, ∏ p ∈ T j,p := by
  rw [Fintype.card_pi]
  have h (j : Fin i) : Fintype.card (TargetDigitGrid (T j.val)) = ∏ p ∈ T j.val,p := by
    rw [← Nat.card_eq_fintype_card]
    exact targetDigitGrid_card _
  simp_rw [h]
  exact Fin.prod_univ_eq_prod_range (fun j : ℕ => ∏ p ∈ T j,p) i

theorem actual_source_complete_assignment_budget :
    ∀ᶠ n : ℕ in atTop, ∀ (i : ℕ) (T : ℕ → Finset ℕ) (L : Finset ℕ)
      (hL : ∀ p ∈ L,p.Prime) [inst : Fintype (Pratt.PrattFKLState L)],
      (∀ p ∈ L,(p:ℝ) ≤ Real.sqrt n) →
      (∀ a < i, ∀ p ∈ T a,p.Prime ∧ 1000^a*n < p ∧ p ≤ 2*(1000^a*n)) →
      (Fintype.card (SourceBadPivotAssignments L T i):ℝ) ≤
        Real.exp (((1000^i*n:ℕ):ℝ)/100) := by
  have hN := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [eventually_ge_atTop (1:ℕ),hN.eventually
      (actual_low_state_count_arbitrary_rate (1/200) (by norm_num))] with n hn hLraw
  intro i T L hL inst hSmall hT
  rw [Fintype.card_prod,source_earlier_assignment_card,Nat.cast_mul]
  have hSmall' := hLraw L hL inst hSmall
  have hs : (Fintype.card (Pratt.PrattFKLState L):ℝ) ≤ Real.exp ((n:ℝ)/200) :=
    hSmall'.trans_eq (by congr 1; ring)
  exact actual_multi_assignment_union_budget n i hn T hT _
    (Nat.cast_nonneg _) hs

#print axioms source_earlier_assignment_card
#print axioms actual_source_complete_assignment_budget
end
end QuantitativePratt
