import Suite.FranklV22YZB21K2Directed

namespace FranklV22YZB21K2FirstCell
open Real Set FranklV22YZIntervals FranklV22YZB21K2Directed
open FranklV22YZB21ActualTwoRateFormula (S2)
open FranklV22YZEarlyRawTransfer (sourceS)

def first : QInterval := ⟨0.629,0.62966796875⟩

theorem first_box_passes : check 0 first=true := by native_decide

theorem original_first_K2_continuous_tile {q : ℝ}
    (Q : q∈Icc (0.629:ℝ) 0.62966796875) :
    (0.000030894641:ℝ)<S2 sourceS q := by
  have R : q∈Icc (0.629:ℝ) 0.800 := ⟨Q.1,Q.2.trans (by norm_num)⟩
  have B : Holds first q := by
    constructor
    · exact_mod_cast Q.1
    · exact_mod_cast Q.2
  have H := check_sound 0 first first_box_passes q B
  rw [sliceE_exact R] at H
  simpa only [threshold,Rat.cast_ofScientific] using H

end FranklV22YZB21K2FirstCell
#print axioms FranklV22YZB21K2FirstCell.original_first_K2_continuous_tile
