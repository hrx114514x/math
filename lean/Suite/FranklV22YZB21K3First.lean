import Suite.FranklV22YZB21K3Mean

namespace FranklV22YZB21K3First
open Real Set FranklV22YZIntervals FranklV22YZB21K3Mean
open FranklV22YZB21ActualTwoRateFormula (S2)
def meanBox : QInterval := ⟨0.6112,0.6113⟩
def fitBox : QInterval := ⟨0.700,0.701⟩
theorem first_mean_box_cert : pass meanBox fitBox = true := by native_decide
theorem original_first_K3_closed_mvt {m0 m1 q : ℝ}
    (U0 : m0∈Icc (0.6112:ℝ) 0.6113) (U1 : m1∈Icc (0.6112:ℝ) 0.6113)
    (V : q∈Icc (0.700:ℝ) 0.701) (O : m0≤m1) :
    S2 m0 q/m0^2 + 5.90174328*(m1-m0) ≤ S2 m1 q/m1^2 := by
  refine original_closed_mean_increase first_mean_box_cert ?_ ?_ ?_ ?_ ?_ ?_ O ?_
  · constructor
    · exact_mod_cast U0.1
    · exact_mod_cast U0.2
  · constructor
    · exact_mod_cast U1.1
    · exact_mod_cast U1.2
  · constructor
    · exact_mod_cast V.1
    · exact_mod_cast V.2
  · exact ⟨U0.1,U0.2.trans (by norm_num)⟩
  · exact ⟨U1.1,U1.2.trans (by norm_num)⟩
  · exact ⟨(by norm_num : (0.629:ℝ)≤0.700).trans V.1,V.2.trans (by norm_num)⟩
  · exact U1.2.trans ((by norm_num : (0.6113:ℝ)≤0.700).trans V.1)
end FranklV22YZB21K3First
#print axioms FranklV22YZB21K3First.original_first_K3_closed_mvt
