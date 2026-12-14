import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

namespace QuantitativePratt
noncomputable section

theorem elementary_three_bad_branches_exp (n : ℝ) (hn : 2000 ≤ n) :
    3*Real.exp (-(23/500)*n) ≤ Real.exp (-(9/200)*n) := by
  have hlog : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  rw [← Real.exp_log (by norm_num : 0 < (3:ℝ)),← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

theorem elementary_three_branch_assignment_absorb (n : ℝ) (hn : 2000 ≤ n) :
    Real.exp (n/100) * (3*Real.exp (-(23/500)*n)) ≤ Real.exp (-n/30) := by
  refine (mul_le_mul_of_nonneg_left (elementary_three_bad_branches_exp n hn) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

#print axioms elementary_three_branch_assignment_absorb
end
end QuantitativePratt
