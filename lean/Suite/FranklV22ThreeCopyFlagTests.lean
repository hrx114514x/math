import Suite.FranklV10MaskedBernoulliProduct

namespace FranklV22ThreeCopyFlagTests
open Finset FranklV10MaskedThresholdProcess
noncomputable section

theorem product_event {I α : Type*} [Fintype I] [Fintype α] [DecidableEq I]
    (w : I→α→ℝ) (good : I→α→Prop)
    [∀ i,DecidablePred (good i)] :
    (∑ z : I→α,if ∀ i,good i (z i) then ∏ i,w i (z i) else 0)=
      ∏ i,∑ b : α,if good i b then w i b else 0 := by
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro z _
  split_ifs with h
  · exact prod_congr rfl (fun i _ => (if_pos (h i)).symm)
  · push_neg at h
    obtain ⟨i,hi⟩ := h
    symm
    apply prod_eq_zero (mem_univ i)
    exact if_neg hi

def testPairMass (p : ℝ) (b : Bool×Bool) : ℝ :=
  bernoulliMass p b.1*bernoulliMass p b.2

/-- With both arms active, the count estimator misses exactly when no
one of the independent tests sees two ones. Its exact miss mass is
the manuscript's (1-p²)^m, not merely a heuristic exponential. -/
theorem both_active_miss (m : ℕ) (p : ℝ) :
    (∑ z : Fin m→Bool×Bool, if ∀ i,z i≠(true,true) then ∏ i,testPairMass p (z i) else 0) =
      (1-p^2)^m := by
  trans (∏ i : Fin m,∑ b : Bool×Bool,if b≠(true,true) then testPairMass p b else 0)
  · convert product_event (I:=Fin m) (fun _ => testPairMass p) (fun _ b => b≠(true,true)) using 1
    all_goals
      apply sum_congr rfl
      intro z _
      split_ifs <;> rfl
  have hsum : (∑ b : Bool×Bool,if b≠(true,true) then testPairMass p b else 0)=1-p^2 := by
    rw [Fintype.sum_prod_type]
    simp [Fintype.sum_bool,testPairMass,bernoulliMass]
    ring
  simp only [hsum,prod_const,card_univ,Fintype.card_fin]

/-- With a single active arm, no positive count is observed exactly
when all its tests are false. -/
theorem one_active_miss (m : ℕ) (p : ℝ) :
    (∑ z : Fin m→Bool, if ∀ i,z i=false then ∏ i,bernoulliMass p (z i) else 0) =
      (1-p)^m := by
  trans (∏ i : Fin m,∑ b : Bool,if b=false then bernoulliMass p b else 0)
  · convert product_event (I:=Fin m) (fun _ => bernoulliMass p) (fun _ b => b=false) using 1
    all_goals
      apply sum_congr rfl
      intro z _
      split_ifs <;> rfl
  simp [Fintype.sum_bool,bernoulliMass]

end
end FranklV22ThreeCopyFlagTests
#print axioms FranklV22ThreeCopyFlagTests.one_active_miss
#print axioms FranklV22ThreeCopyFlagTests.both_active_miss
