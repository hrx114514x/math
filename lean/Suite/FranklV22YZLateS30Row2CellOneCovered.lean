import Suite.FranklV22YZLateS30Row2StripAdapter
import Suite.FranklV22YZLateS30Row2CellOneStripNear
import Suite.FranklV22YZLateS30Row2CellOneStripMed
import Suite.FranklV22YZLateS30Row2CellOneStripFar
import Suite.FranklV22YZLateS30Row2CellOneStripHigh
import Suite.FranklV22YZLateS30Row2RemainingTailDiagnostic
import Suite.FranklV22YZLateS30Row2AdaptiveUpperA

namespace FranklV22YZLateS30Outer001Row2AdaptiveComponents
open Set FranklV22YZIntervals
open FranklV22YZLateOuterRowCoefficients (Row)
open FranklV22YZLateS30Outer001TileParameters
open FranklV22YZLateS30Row2HighEdgeCells (qCell buildAt)
open FranklV22YZLateS30Outer001RowAssembly (reprice)
open FranklV22YZLateS30Row2LowerStrips
open FranklV22YZLateS30Outer001Row2Diagnostic
open FranklV22YZLateS30Row2AdaptiveUpper
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZEarlyTangent (A0)

theorem actual_cell_one_lower_all_strips (j : Fin 4) : stripCheck 1 j=true := by
  fin_cases j
  · exact actual_cell_one_strip_near
  · exact actual_cell_one_strip_med
  · exact actual_cell_one_strip_far
  · exact actual_cell_one_strip_high

theorem original_row2_cell_one_genuine_paid :
    ∃ r : Row,buildAt 1=some r ∧ admissible (reprice r 0.012)=true ∧
    ∀ {q u y w : ℝ}, Holds (qCell 1) q → q∈Ioc (0:ℝ) 1 →
      0<u → u≤y → y≤1 → w∈Icc (0:ℝ) 1 → w*A0 u+(1-w)*A0 y=A0 q →
      0<genuinePaidPair (reprice r 0.012) u y w := by
  have T : tailOnly 1=true := all_first_fourteen_tail_exact 1 (by decide)
  have U : adaptiveUpper 1=true := List.all_eq_true.mp upper_blockA_exact 1 (by decide)
  obtain ⟨r,HR⟩ := checked_build_from_tail T
  obtain ⟨A,G⟩ := genuine_first_pair_from_strips T (Or.inr actual_cell_one_lower_all_strips) (Or.inr U) HR
  exact ⟨r,HR,A,G⟩

end FranklV22YZLateS30Outer001Row2AdaptiveComponents
#print axioms FranklV22YZLateS30Outer001Row2AdaptiveComponents.original_row2_cell_one_genuine_paid
