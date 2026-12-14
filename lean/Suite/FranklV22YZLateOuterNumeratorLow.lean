import Suite.FranklV22YZLateOuterNumeratorBoxes
import Suite.FranklV22YZLateOuterNumeratorAllowance
namespace FranklV22YZLateOuterNumeratorLow
open Set Real FranklV22YZIntervals FranklV22YZLateOuterNumerator

def firstEightMeans : QInterval := ⟨0.6112,0.62063875⟩

set_option maxRecDepth 9000 in
set_option maxHeartbeats 3000000 in
theorem firstEight_original_derivative_check :
  coverNumerator 0.001 0.29524 7 firstEightMeans=true := by native_decide

theorem original_firstEight_late_paid_derivative {q m : ℝ}
    (HM : Holds firstEightMeans m) (Q : q∈Ioo (0:ℝ) 1) (qr : q≤(roof:ℝ)) :
    ∃ d, HasDerivAt (normalizedTail 0.001 q) (d/m^3) m ∧ (0.29524:ℝ)<d := by
  have mp : 0<m := lt_of_lt_of_le
    (show (0:ℝ)<(firstEightMeans.lo:ℝ) by norm_num [firstEightMeans,Rat.cast_ofScientific]) HM.1
  obtain ⟨d,D,E⟩ := coverNumerator_sound 7 firstEight_original_derivative_check HM mp Q qr
  refine ⟨d,D,?_⟩
  simpa only [Rat.cast_ofScientific] using E

end FranklV22YZLateOuterNumeratorLow
#print axioms FranklV22YZLateOuterNumeratorLow.original_firstEight_late_paid_derivative
