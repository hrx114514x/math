import Suite.FranklS31RowFiveExpandedActual
import Suite.FranklS31RowFiveUpperActual
namespace FranklS31RowFiveNewActual
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference
theorem actual_row_five_joined_north {x y q : ℝ}
    (hx : x∈Icc (0.076:ℝ) 0.086) (hy : y∈Icc (0.976:ℝ) 0.987)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) :
    -(0.007:ℝ)≤actualPair (4:Fin 7) q x y-exactDebit 0.2596373 := by
  by_cases H : y≤(0.982:ℝ)
  · exact actual_row_five_expanded_rectangle hx ⟨hy.1,H⟩ hq
  · exact actual_row_five_upper_rectangle hx ⟨(lt_of_not_ge H).le,hy.2⟩ hq
end FranklS31RowFiveNewActual
#print axioms FranklS31RowFiveNewActual.actual_row_five_joined_north
