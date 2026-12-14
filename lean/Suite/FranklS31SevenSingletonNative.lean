import Suite.FranklS31SevenSingletonCore

namespace FranklS31SevenSingleton
open FranklS31Directed FranklS31AllOriginalRankDebits FranklS31OriginalDebitDifference
/-- A native evaluation witness; this leaf uses Lean.ofReduceBool. -/
theorem row_0_witness : check (0:Fin 7)=true := by native_decide

/-- A native evaluation witness; this leaf uses Lean.ofReduceBool. -/
theorem row_1_witness : check (1:Fin 7)=true := by native_decide

/-- A native evaluation witness; this leaf uses Lean.ofReduceBool. -/
theorem row_2_witness : check (2:Fin 7)=true := by native_decide

/-- A native evaluation witness; this leaf uses Lean.ofReduceBool. -/
theorem row_3_witness : check (3:Fin 7)=true := by native_decide

/-- A native evaluation witness; this leaf uses Lean.ofReduceBool. -/
theorem row_4_witness : check (4:Fin 7)=true := by native_decide

/-- A native evaluation witness; this leaf uses Lean.ofReduceBool. -/
theorem row_5_witness : check (5:Fin 7)=true := by native_decide

/-- A native evaluation witness; this leaf uses Lean.ofReduceBool. -/
theorem row_6_witness : check (6:Fin 7)=true := by native_decide

theorem row_witness (j : Fin 7) : check j=true := by
  fin_cases j
  · exact row_0_witness
  · exact row_1_witness
  · exact row_2_witness
  · exact row_3_witness
  · exact row_4_witness
  · exact row_5_witness
  · exact row_6_witness

theorem all_seven_original_singleton_net (j : Fin 7) {q : ℝ}
    (hq : q∈Set.Icc (0.85248:ℝ) 0.8556) :
    -((stripe j).debitAllowance:ℝ)≤(expression j).real (env q)-exactDebit ((originalSeven j).κ:ℝ) :=
  verified_cells_yield_literal_net (row_witness j) hq

end FranklS31SevenSingleton
#print axioms FranklS31SevenSingleton.row_0_witness
#print axioms FranklS31SevenSingleton.all_seven_original_singleton_net
