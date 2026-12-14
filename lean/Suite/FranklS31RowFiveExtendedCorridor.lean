import Suite.FranklS31RowFiveCenteredEast
import Suite.FranklS31RowFiveJoinedCorridor
import Suite.FranklS31RowFiveCenteredSouthwide
namespace FranklS31RowFiveCentered
open Set FranklS31ActualSmallTail FranklS31OriginalDebitDifference
theorem actual_row_five_extended_corridor {x y q : ℝ}
    (hx : x∈Icc (0.076:ℝ) 0.098) (hy : y∈Icc (0.970:ℝ) 0.987)
    (hq : q∈Icc (0.85248:ℝ) 0.8556) :
    -(0.007:ℝ)≤actualPair (4:Fin 7) q x y-exactDebit 0.2596373 := by
  by_cases h1 : x≤(0.086:ℝ)
  · exact actual_row_five_joined_corridor ⟨hx.1,h1⟩ hy hq
  · by_cases h2 : y≤(0.975:ℝ)
    · by_cases h3 : x≤(0.090:ℝ)
      · exact actual_row_five_centered_southwide
          ⟨(by norm_num : (0.072:ℝ)≤0.076).trans hx.1,h3⟩ ⟨hy.1,h2⟩ hq
      · exact actual_row_five_east_new hq (Or.inl ⟨⟨(lt_of_not_ge h3).le,hx.2⟩,⟨hy.1,h2⟩⟩)
    · exact actual_row_five_east_new hq (Or.inr ⟨⟨(lt_of_not_ge h1).le,hx.2⟩,⟨(lt_of_not_ge h2).le,hy.2⟩⟩)
end FranklS31RowFiveCentered
#print axioms FranklS31RowFiveCentered.actual_row_five_extended_corridor
