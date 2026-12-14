import Suite.FranklS31RowFiveWideCorridor
import Suite.FranklS31RowFiveCenteredNorthernExtension
namespace FranklS31RowFiveCentered
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference
theorem actual_row_five_wide_corridor_to995 {x y q : ℝ}
    (hx : x∈Icc (0.060:ℝ) 0.098) (hy : y∈Icc (0.970:ℝ) 0.995)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) :
    -(0.007:ℝ)≤actualPair (4:Fin 7) q x y-exactDebit 0.2596373 := by
  by_cases H : y≤(0.987:ℝ)
  · exact actual_row_five_wide_corridor hx ⟨hy.1,H⟩ hq
  · exact actual_row_five_centered_northern_extension hx ⟨(lt_of_not_ge H).le,hy.2⟩ hq
end FranklS31RowFiveCentered
#print axioms FranklS31RowFiveCentered.actual_row_five_wide_corridor_to995
