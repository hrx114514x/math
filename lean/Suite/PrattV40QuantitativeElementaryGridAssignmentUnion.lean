import Suite.PrattV40QuantitativeElementaryGridThreeBranches
import Suite.PrattV40QuantitativeTargetGridFintype

namespace QuantitativePratt
open Classical
open scoped BigOperators
noncomputable section

/-- The literal union over all low-state/earlier assignments, measured in
the target grid. No independence with the actual history is presumed. -/
theorem actual_three_grid_assignment_union {A : Type*} [Fintype A]
    (T : Finset ℕ) (n : ℝ)
    (hA : (Fintype.card A:ℝ) ≤ Real.exp (n/100)) (bad : A → TargetDigitGrid T → Prop)
    (hBad : ∀ a, (Nat.card {x : TargetDigitGrid T // bad a x}:ℝ) ≤
      ((∏ p ∈ T,p:ℕ):ℝ)*Real.exp (-(9/200)*n)) (hn : 0 ≤ n) :
    (Nat.card {x : TargetDigitGrid T // ∃ a,bad a x}:ℝ) ≤
      ((∏ p ∈ T,p:ℕ):ℝ)*Real.exp (-n/30) := by
  let Ω := TargetDigitGrid T
  let F (a : A) : Finset Ω := Finset.univ.filter (bad a)
  have hEq : (Finset.univ : Finset Ω).filter (fun x => ∃ a,bad a x) = Finset.univ.biUnion F := by
    ext t
    simp [F]
  rw [← card_filter_univ_eq_nat_card_subtype,hEq]
  have hh : ((Finset.univ.biUnion F).card:ℝ) ≤ ∑ a : A,((F a).card:ℝ) := by
    exact_mod_cast Finset.card_biUnion_le
  have hF (a : A) : ((F a).card:ℝ) ≤
      ((∏ p ∈ T,p:ℕ):ℝ)*Real.exp (-(9/200)*n) := by
    rw [show (F a).card = Nat.card {x : Ω // bad a x} from card_filter_univ_eq_nat_card_subtype _]
    exact hBad a
  refine hh.trans ((Finset.sum_le_sum (fun a _ => hF a)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hm := mul_le_mul_of_nonneg_right hA (show
    0 ≤ ((∏ p ∈ T,p:ℕ):ℝ)*Real.exp (-(9/200)*n) by positivity)
  refine hm.trans ?_
  rw [mul_left_comm,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

#print axioms actual_three_grid_assignment_union
end
end QuantitativePratt
