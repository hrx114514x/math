import Suite.FranklS31RowTwoExpandedActual
import Suite.FranklS31RowTwoSouthernActual
import Suite.FranklS31RowTwoWestActual
import Suite.FranklS31RowTwoEastActual

namespace FranklS31RowTwoNewActual
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference
theorem actual_row_two_joined_rectangle {x y q : ℝ}
    (hx : x∈Icc (0.008:ℝ) 0.025) (hy : y∈Icc (0.960:ℝ) 0.975)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) :
    -(0.007:ℝ)≤actualPair (1:Fin 7) q x y-exactDebit 0.1687919 := by
  by_cases H : y≤(0.966:ℝ)
  · exact actual_row_two_southern_rectangle hx ⟨hy.1,H⟩ hq
  · have Y : y∈Icc (0.966:ℝ) 0.975 := ⟨(lt_of_not_ge H).le,hy.2⟩
    by_cases h1 : x≤(0.013:ℝ)
    · exact actual_row_two_west_rectangle ⟨hx.1,h1⟩ Y hq
    · by_cases h2 : x≤(0.018:ℝ)
      · exact actual_row_two_expanded_rectangle ⟨(lt_of_not_ge h1).le,h2⟩ Y hq
      · exact actual_row_two_east_rectangle ⟨(lt_of_not_ge h2).le,hx.2⟩ Y hq
end FranklS31RowTwoNewActual
#print axioms FranklS31RowTwoNewActual.actual_row_two_joined_rectangle
