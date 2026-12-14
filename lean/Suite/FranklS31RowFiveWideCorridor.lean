import Suite.FranklS31RowFiveCenteredWest
import Suite.FranklS31RowFiveExtendedCorridor
import Suite.FranklS31RowFiveCenteredSouthwide
namespace FranklS31RowFiveCentered
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference
theorem actual_row_five_wide_corridor {x y q : ℝ}
    (hx : x∈Icc (0.060:ℝ) 0.098) (hy : y∈Icc (0.970:ℝ) 0.987)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) :
    -(0.007:ℝ)≤actualPair (4:Fin 7) q x y-exactDebit 0.2596373 := by
  by_cases h1 : (0.076:ℝ)≤x
  · exact actual_row_five_extended_corridor ⟨h1,hx.2⟩ hy hq
  · by_cases h2 : y≤(0.975:ℝ)
    · by_cases h3 : (0.072:ℝ)≤x
      · exact actual_row_five_centered_southwide
          ⟨h3,(lt_of_not_ge h1).le.trans (by norm_num)⟩ ⟨hy.1,h2⟩ hq
      · exact actual_row_five_west_new hq (Or.inl ⟨⟨hx.1,(lt_of_not_ge h3).le⟩,⟨hy.1,h2⟩⟩)
    · exact actual_row_five_west_new hq (Or.inr ⟨⟨hx.1,(lt_of_not_ge h1).le⟩,⟨(lt_of_not_ge h2).le,hy.2⟩⟩)
end FranklS31RowFiveCentered
#print axioms FranklS31RowFiveCentered.actual_row_five_wide_corridor
