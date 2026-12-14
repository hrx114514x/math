import Suite.FranklV22YZB21K3PaidTiles

namespace FranklV22YZB21K3PaidHigh
open Real Set FranklV22YZIntervals
open FranklV22YZB21K3PaidTiles
open FranklV22YZB21K3Compact (paidNumerator paidNumerator_positive_iff compactSlope actual_original_K3_compact_slope_closed)
open FranklV22YZB21ActualTwoRateFormula (S2)

def lowerMean : QInterval := ⟨0.633,0.637⟩
def upperMean : QInterval := ⟨0.637,0.640⟩
def highFit : QInterval := ⟨0.7875,0.800⟩

theorem both_actual_cells_pass :
    (check 5 lowerMean highFit && check 5 upperMean highFit) = true := by native_decide

theorem original_K3_high_fit_paid {m q : ℝ}
    (M : m∈Icc (0.633:ℝ) 0.640) (Q : q∈Icc (0.7875:ℝ) 0.800) :
    (5.90174328:ℝ)<compactSlope m q ∧
    HasDerivWithinAt (fun u=>S2 u q/u^2) (compactSlope m q)
      (Icc (0.6112:ℝ) 0.640 ∩ Iic q) m := by
  have MR : m∈Icc (0.6112:ℝ) 0.640 := ⟨(by norm_num : (0.6112:ℝ)≤0.633).trans M.1,M.2⟩
  have QR : q∈Icc (0.629:ℝ) 0.800 := ⟨(by norm_num : (0.629:ℝ)≤0.7875).trans Q.1,Q.2⟩
  have MQ : m≤q := M.2.trans ((by norm_num : (0.640:ℝ)≤0.7875).trans Q.1)
  have HQ : Holds highFit q := by
    constructor
    · exact_mod_cast Q.1
    · exact_mod_cast Q.2
  have Box : 0<paidNumerator m q := by
    obtain ⟨A,B⟩ := Bool.and_eq_true_iff.mp both_actual_cells_pass
    by_cases H : m≤0.637
    · have HM : Holds lowerMean m := by
        constructor
        · exact_mod_cast M.1
        · exact_mod_cast H
      exact check_sound 5 _ _ A HM HQ MR QR MQ
    · have HM : Holds upperMean m := by
        constructor
        · exact_mod_cast (lt_of_not_ge H).le
        · exact_mod_cast M.2
      exact check_sound 5 _ _ B HM HQ MR QR MQ
  exact ⟨(paidNumerator_positive_iff (by linarith [M.1]) (by linarith [Q.1])).mp Box,
    actual_original_K3_compact_slope_closed MR QR MQ⟩

end FranklV22YZB21K3PaidHigh
#print axioms FranklV22YZB21K3PaidHigh.both_actual_cells_pass
#print axioms FranklV22YZB21K3PaidHigh.original_K3_high_fit_paid
