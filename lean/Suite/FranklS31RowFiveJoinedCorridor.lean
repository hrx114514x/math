import Suite.FranklS31RowFiveCenteredSouthwide
import Suite.FranklS31RowFiveCenteredSeam
import Suite.FranklS31RowFiveJoinedNorth
namespace FranklS31RowFiveCentered
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference
theorem actual_row_five_joined_corridor {x y q : ℝ}
    (hx : x∈Icc (0.076:ℝ) 0.086) (hy : y∈Icc (0.970:ℝ) 0.987)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) :
    -(0.007:ℝ)≤actualPair (4:Fin 7) q x y-exactDebit 0.2596373 := by
  by_cases H : y≤(0.975:ℝ)
  · have X : x∈Icc (0.072:ℝ) 0.090 :=
      ⟨(by norm_num : (0.072:ℝ)≤0.076).trans hx.1,hx.2.trans (by norm_num)⟩
    exact actual_row_five_centered_southwide X ⟨hy.1,H⟩ hq
  · by_cases K : y≤(0.976:ℝ)
    · exact actual_row_five_centered_seam hx ⟨(lt_of_not_ge H).le,K⟩ hq
    · exact FranklS31RowFiveNewActual.actual_row_five_joined_north hx ⟨(lt_of_not_ge K).le,hy.2⟩ hq
end FranklS31RowFiveCentered
#print axioms FranklS31RowFiveCentered.actual_row_five_joined_corridor
