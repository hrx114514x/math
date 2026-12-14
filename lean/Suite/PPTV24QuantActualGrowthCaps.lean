import Suite.PPTV24QuantActualStageCardinalities

namespace LeanSuite.PPTSlot
open scoped BigOperators
noncomputable section

def quantGrowthTestBudget (m : ℕ) : ℕ→ℕ
  | 0=>(quantGrowthInitialBob m)^6
  | j+1=>(quantGrowthTestBudget m j)^128

def quantGrowthDimBudget (m : ℕ) : ℕ→ℕ
  | 0=>quantGrowthInitialBob m
  | j+1=>(quantGrowthDimBudget m j)^128*
      (quantGrowthTestBudget m (j+1)*quantGrowthTestSize (j+1))

theorem quant_growth_budget_positive (m j : ℕ) :
    0<quantGrowthTestBudget m j ∧ 0<quantGrowthDimBudget m j := by
  induction j with
  | zero=>
    simp only [quantGrowthTestBudget,quantGrowthDimBudget,quantGrowthInitialBob]
    constructor <;> positivity
  | succ j ih=>
    obtain ⟨u,v⟩:=ih
    have s := quant_growth_test_size_pos (j+1)
    constructor
    · simp only [quantGrowthTestBudget]; positivity
    · change 0<(quantGrowthDimBudget m j)^128*((quantGrowthTestBudget m j)^128*quantGrowthTestSize (j+1))
      positivity

theorem quant_growth_budget_caps_next (m j : ℕ) (P : Type) [Fintype P]
    (hP : Fintype.card P≤quantGrowthTestBudget m j) :
    Fintype.card (QuantTestAssignment P 32)≤quantGrowthTestBudget m (j+1) ∧
      Fintype.card (QuantNewLabel P 32 (quantGrowthTestSize j))≤quantGrowthDimBudget m (j+1) ∧
      (quantGrowthDimBudget m j)^128≤quantGrowthDimBudget m (j+1) := by
  have P' : Fintype.card (QuantTestAssignment P 32)≤quantGrowthTestBudget m (j+1) := by
    rw [quant_actual_next_assignments_size,quantGrowthTestBudget]
    exact Nat.pow_le_pow_left hP _
  have dpos : 0<quantGrowthDimBudget m j := (quant_growth_budget_positive m j).2
  have ppos : 0<quantGrowthTestBudget m (j+1) := (quant_growth_budget_positive m (j+1)).1
  have spos := quant_growth_test_size_pos (j+1)
  have dpow : 1≤(quantGrowthDimBudget m j)^128 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have ppow : 1≤quantGrowthTestBudget m (j+1)*quantGrowthTestSize (j+1) :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine ⟨P',?_,?_⟩
  · rw [quant_actual_next_labels_size,quantGrowthDimBudget]
    have M := Nat.mul_le_mul P' (show quantGrowthTestSize (j+1)≤quantGrowthTestSize (j+1) by rfl)
    exact M.trans (by simpa only [one_mul] using Nat.mul_le_mul_right _ dpow)
  · rw [quantGrowthDimBudget]
    simpa only [mul_one] using Nat.mul_le_mul_left ((quantGrowthDimBudget m j)^128) ppow

theorem quant_growth_dim_budget_terminal (m : ℕ) :
    quantGrowthDimBudget m m≤quantGrowthBase^((1+7*m)*256^m:ℕ) := by
  have h := quant_growth_stage_dimension_bound m (quantGrowthTestBudget m) (quantGrowthDimBudget m)
    (by simp [quantGrowthTestBudget]) (fun _=>le_rfl) (by simp [quantGrowthDimBudget])
    (fun _=>le_rfl) m le_rfl
  simpa only [←mul_assoc,←mul_pow,show (2*128:ℕ)=256 by decide, mul_assoc] using h

#print axioms quant_growth_budget_caps_next
#print axioms quant_growth_dim_budget_terminal
end
end LeanSuite.PPTSlot
