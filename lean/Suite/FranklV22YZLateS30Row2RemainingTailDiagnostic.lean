import Suite.FranklV22YZLateS30Row2CellZeroTailDiagnostic
namespace FranklV22YZLateS30Outer001Row2Diagnostic
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem tiles_one_to_thirteen_tail_exact : (List.range' 1 13).all tailOnly=true := by native_decide
theorem all_first_fourteen_tail_exact (i : ℕ) (H : i<14) : tailOnly i=true := by
  by_cases Z : i=0
  · subst i
    exact tile_zero_tail_exact
  · exact (List.all_eq_true.mp tiles_one_to_thirteen_tail_exact) i
      (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end FranklV22YZLateS30Outer001Row2Diagnostic
#print axioms FranklV22YZLateS30Outer001Row2Diagnostic.all_first_fourteen_tail_exact
