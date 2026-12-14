import Suite.FranklS31RowSixCoreNorthJoin
import Suite.FranklS31RowSixWestNorthTiles
import Suite.FranklS31RowSixWestFarNorthTiles

namespace FranklS31RowSixFullNorthJoin
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference

/-- Closes the previously missing northwest part, so no L-shape premise
remains on this full-width slab. -/
theorem actual_row_six_full_north_rectangle {x y q : ℝ}
    (hx : x∈Icc (0.522:ℝ) 0.580) (hy : y∈Icc (0.9768:ℝ) 0.983)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) :
    -(0.007:ℝ)≤actualPair (5:Fin 7) q x y-exactDebit 0.2774133 := by
  by_cases L : y≤0.9812
  · exact FranklS31RowSixCoreNorthJoin.actual_row_six_core_north hx hy (Or.inl L) hq
  by_cases R : (0.545:ℝ)≤x
  · exact FranklS31RowSixCoreNorthJoin.actual_row_six_core_north hx hy (Or.inr R) hq
  have X : x∈Icc (0.522:ℝ) 0.545 := ⟨hx.1,le_of_not_ge R⟩
  by_cases M : y≤0.9821
  · exact FranklS31RowSixWestNorthTiles.actual_row_six_west_north_first_tiles X ⟨le_of_not_ge L,M⟩ hq
  · exact FranklS31RowSixWestFarNorthTiles.actual_row_six_west_far_north_tiles X ⟨le_of_not_ge M,hy.2⟩ hq

end FranklS31RowSixFullNorthJoin
#print axioms FranklS31RowSixFullNorthJoin.actual_row_six_full_north_rectangle
