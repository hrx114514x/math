import Suite.FranklV22YZB21K2Ranges

namespace FranklV22YZB21K2Ranges
open Real Set FranklV22YZIntervals FranklV22YZB21K2Directed
open FranklV22YZB21ActualTwoRateFormula (S2)
open FranklV22YZEarlyRawTransfer (sourceS)
def hardCore : QInterval := ⟨0.645,0.655⟩
theorem hardCore_cert : check 10 hardCore = true := by native_decide
theorem hardCore_actual {q : ℝ} (Q : q∈Icc (0.645:ℝ) 0.655) :
    (0.000030894641:ℝ)<S2 sourceS q := by
  apply consume 10 hardCore hardCore_cert
  · exact ⟨(by norm_num : (0.629:ℝ)≤0.645).trans Q.1, Q.2.trans (by norm_num)⟩
  · constructor
    · exact_mod_cast Q.1
    · exact_mod_cast Q.2
end FranklV22YZB21K2Ranges
#print axioms FranklV22YZB21K2Ranges.hardCore_actual
#print axioms FranklV22YZB21K2Ranges.hardCore_actual
