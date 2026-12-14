import Suite.FranklV22YZB21K2FirstCell
import Suite.FranklV22YZB21K2Ranges
import Suite.FranklV22YZB21K2HardCore
import Suite.FranklV22YZB21K2Left
import Suite.FranklV22YZB21K2Right

namespace FranklV22YZB21K2Whole
open Set FranklV22YZB21K2Ranges
open FranklV22YZB21ActualTwoRateFormula (S2)
open FranklV22YZEarlyRawTransfer (sourceS)

theorem original_K2_full_base_slice {q : ℝ}
    (Q : q∈Icc (0.629:ℝ) 0.800) :
    (0.000030894641:ℝ)<S2 sourceS q := by
  by_cases h1 : q≤0.62966796875
  · exact FranklV22YZB21K2FirstCell.original_first_K2_continuous_tile ⟨Q.1,h1⟩
  by_cases h2 : q≤0.645
  · exact left_actual ⟨(lt_of_not_ge h1).le,h2⟩
  by_cases h3 : q≤0.655
  · exact hardCore_actual ⟨(lt_of_not_ge h2).le,h3⟩
  by_cases h4 : q≤0.700
  · exact right_actual ⟨(lt_of_not_ge h3).le,h4⟩
  · exact high_actual ⟨(lt_of_not_ge h4).le,Q.2⟩

end FranklV22YZB21K2Whole
#print axioms FranklV22YZB21K2Whole.original_K2_full_base_slice
