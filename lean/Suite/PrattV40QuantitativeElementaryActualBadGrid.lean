import Suite.PrattV40QuantitativeElementaryGridAssignmentUnion

namespace QuantitativePratt
open Classical
open scoped BigOperators
noncomputable section

def sourceExtendedBadAssignmentGrid {A : Type*} (T : Finset ℕ)
    (bad : A → TargetDigitGrid T → Prop) : Finset (ℕ → ℕ) :=
  ((Finset.univ : Finset (TargetDigitGrid T)).filter (fun x => ∃ a,bad a x)).image
    (extendTargetDigits T)

theorem source_extended_bad_assignment_grid_card {A : Type*} [Fintype A]
    (T : Finset ℕ) (n : ℝ)
    (hA : (Fintype.card A:ℝ) ≤ Real.exp (n/100)) (bad : A → TargetDigitGrid T → Prop)
    (hBad : ∀ a, (Nat.card {x : TargetDigitGrid T // bad a x}:ℝ) ≤
      ((∏ p ∈ T,p:ℕ):ℝ)*Real.exp (-(9/200)*n)) (hn : 0 ≤ n) :
    ((sourceExtendedBadAssignmentGrid T bad).card:ℝ) ≤
      ((∏ p ∈ T,p:ℕ):ℝ)*Real.exp (-n/30) := by
  unfold sourceExtendedBadAssignmentGrid
  rw [extended_bad_card,card_filter_univ_eq_nat_card_subtype]
  exact actual_three_grid_assignment_union T n hA bad hBad hn

theorem actualTargetVector_extended_bad_assignment_iff {A : Type*} {P : Finset ℕ}
    (hP : ∀ p ∈ P,p.Prime) (T : Finset ℕ) (hT : T ⊆ P) (b : Pratt.PrattFKLState P)
    (bad : A → TargetDigitGrid T → Prop) :
    actualTargetVector T hT b ∈ sourceExtendedBadAssignmentGrid T bad ↔
      ∃ a,bad a (actualTargetDigits hP T hT b) := by
  unfold sourceExtendedBadAssignmentGrid
  rw [actualTargetVector_mem_extended_bad hP T hT b]
  simp

#print axioms source_extended_bad_assignment_grid_card
#print axioms actualTargetVector_extended_bad_assignment_iff
end
end QuantitativePratt
