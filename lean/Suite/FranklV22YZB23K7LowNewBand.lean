import Suite.FranklV22YZB23K7LowCover
namespace FranklV22YZB23K7LowNewBand
open Set FranklV22YZIntervals
open FranklV22YZB23K7LowCover (cover cover_sound)
open FranklV22YZB23K6CommonCurvature (U)
open FranklV22YZB23K6Reciprocal (R)
open FranklV22YZB23K6ActualQuotient (V w)
open FranklV22YZB21ActualTwoRateFormula (S2)
open FranklV22YZEarlyRawTransfer (sourceS)
def Xb : QInterval := ⟨0.0625,0.099⟩
def Qb : QInterval := ⟨0.629,0.700⟩
theorem cert : cover 12 Xb Qb=true := by native_decide
theorem actual_K7_low_left_new_band {q x : ℝ}
    (Q : q∈Icc (0.629:ℝ) 0.700) (X : x∈Icc (0.0625:ℝ) 0.099) :
    (0.000000047323:ℝ)<S2 sourceS q/sourceS^2-0.000010*w q+
      U q x-w q*V q x/R q x+0.000010*R q x := by
  have QH : Holds Qb q := ⟨by exact_mod_cast Q.1,by exact_mod_cast Q.2⟩
  have XH : Holds Xb x := ⟨by exact_mod_cast X.1,by exact_mod_cast X.2⟩
  exact cover_sound 12 XH QH Q (by linarith [X.1]) (by linarith [X.2,Q.1]) cert
end FranklV22YZB23K7LowNewBand
#print axioms FranklV22YZB23K7LowNewBand.actual_K7_low_left_new_band

