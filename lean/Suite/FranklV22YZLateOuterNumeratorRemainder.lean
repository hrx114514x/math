import Suite.FranklV22YZLateOuterNumeratorBoxes

namespace FranklV22YZLateOuterNumeratorRemainder
open Set Real FranklV22YZIntervals FranklV22YZLateOuterNumerator

def remainingMeans : QInterval := ⟨0.62063875,0.91324⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem remaining_original_derivative_check :
    coverNumerator 0.001 0.29524 10 remainingMeans=true := by native_decide

theorem original_remaining_late_paid_derivative {q m : ℝ}
    (HM : Holds remainingMeans m) (Q : q∈Ioo (0:ℝ) 1) (qr : q≤(roof:ℝ)) :
    ∃ d, HasDerivAt (normalizedTail 0.001 q) (d/m^3) m ∧ (0.29524:ℝ)<d := by
  have mp : 0<m := lt_of_lt_of_le
    (show (0:ℝ)<(remainingMeans.lo:ℝ) by norm_num [remainingMeans,Rat.cast_ofScientific]) HM.1
  obtain ⟨d,D,E⟩ := coverNumerator_sound 10 remaining_original_derivative_check HM mp Q qr
  refine ⟨d,D,?_⟩
  simpa only [Rat.cast_ofScientific] using E

end FranklV22YZLateOuterNumeratorRemainder
#print axioms FranklV22YZLateOuterNumeratorRemainder.original_remaining_late_paid_derivative
