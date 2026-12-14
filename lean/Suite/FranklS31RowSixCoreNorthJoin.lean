import Suite.FranklS31RowSixCenteredTallBand
import Suite.FranklS31RowSixNorthTiles
import Suite.FranklS31RowSixFarNorthTiles

namespace FranklS31RowSixCoreNorthJoin
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference

/-- Exact union of the full-width tall core and the narrower north tiles.
The seam y=0.9812 and all internal tile edges are included. -/
theorem actual_row_six_core_north {x y q : ℝ}
    (hx : x∈Icc (0.522:ℝ) 0.580) (hy : y∈Icc (0.9768:ℝ) 0.983)
    (region : y≤0.9812 ∨ (0.545:ℝ)≤x)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) :
    -(0.007:ℝ)≤actualPair (5:Fin 7) q x y-exactDebit 0.2774133 := by
  by_cases L : y≤0.9812
  · exact FranklS31RowSixCenteredTallBand.actual_row_six_centered_tall_band hx ⟨hy.1,L⟩ hq
  have H : (0.545:ℝ)≤x := region.resolve_left L
  by_cases M : y≤0.9821
  · exact FranklS31RowSixNorthTiles.actual_row_six_north_first_tiles
      ⟨H,hx.2⟩ ⟨le_of_not_ge L,M⟩ hq
  · exact FranklS31RowSixFarNorthTiles.actual_row_six_far_north_tiles
      ⟨H,hx.2⟩ ⟨le_of_not_ge M,hy.2⟩ hq

theorem actual_row_six_max_height_rectangle {x y q : ℝ}
    (hx : x∈Icc (0.545:ℝ) 0.580) (hy : y∈Icc (0.9768:ℝ) 0.983)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) :
    -(0.007:ℝ)≤actualPair (5:Fin 7) q x y-exactDebit 0.2774133 :=
  actual_row_six_core_north ⟨(by norm_num : (0.522:ℝ)≤0.545).trans hx.1,hx.2⟩ hy (Or.inr hx.1) hq

end FranklS31RowSixCoreNorthJoin
#print axioms FranklS31RowSixCoreNorthJoin.actual_row_six_core_north
#print axioms FranklS31RowSixCoreNorthJoin.actual_row_six_max_height_rectangle
