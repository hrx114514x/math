import Suite.FranklS31RowFiveTopCenteredNumeric
import Suite.FranklS31RowFiveClosedTopEndpoint
import Suite.FranklS31RowFiveWideCorridorTo995
namespace FranklS31RowFiveTopCentered
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference
theorem actual_row_five_wide_corridor_to_one {x y q : ℝ}
    (hx : x∈Icc (0.060:ℝ) 0.098) (hy : y∈Icc (0.970:ℝ) 1)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) :
    -(0.007:ℝ)≤actualPair (4:Fin 7) q x y-exactDebit 0.2596373 := by
  by_cases h1 : y≤(0.995:ℝ)
  · exact FranklS31RowFiveCentered.actual_row_five_wide_corridor_to995 hx ⟨hy.1,h1⟩ hq
  · by_cases h2 : y<1
    · exact actual_row_five_xcentered_open_top_collar hx ⟨(lt_of_not_ge h1).le,hy.2⟩ h2 hq
    · have E : y=1 := le_antisymm hy.2 (le_of_not_gt h2)
      exact FranklS31RowFiveClosedTop.actual_row_five_closed_top_endpoint hx ⟨E.ge,hy.2⟩ hq
end FranklS31RowFiveTopCentered
#print axioms FranklS31RowFiveTopCentered.actual_row_five_wide_corridor_to_one
