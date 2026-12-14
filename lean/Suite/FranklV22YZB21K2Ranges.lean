import Suite.FranklV22YZB21K2Directed
namespace FranklV22YZB21K2Ranges
open Real Set FranklV22YZIntervals FranklV22YZB21K2Directed
open FranklV22YZB21ActualTwoRateFormula (S2)
open FranklV22YZEarlyRawTransfer (sourceS)
theorem consume (n : ℕ) (I : QInterval) (B : check n I = true)
    {q : ℝ} (Q : q∈Icc (0.629:ℝ) 0.800) (Q' : Holds I q) :
    (0.000030894641:ℝ)<S2 sourceS q := by
  have H := check_sound n I B q Q'
  rw [sliceE_exact Q] at H
  simpa only [threshold,Rat.cast_ofScientific] using H

def high : QInterval := ⟨0.700,0.800⟩
theorem high_cert : check 8 high = true := by native_decide
theorem high_actual {q : ℝ} (Q : q∈Icc (0.700:ℝ) 0.800) :
    (0.000030894641:ℝ)<S2 sourceS q := by
  apply consume 8 high high_cert
  · exact ⟨(by norm_num : (0.629:ℝ)≤0.700).trans Q.1, Q.2.trans (by norm_num)⟩
  · constructor
    · exact_mod_cast Q.1
    · exact_mod_cast Q.2
#print axioms FranklV22YZB21K2Ranges.high_actual

end FranklV22YZB21K2Ranges
