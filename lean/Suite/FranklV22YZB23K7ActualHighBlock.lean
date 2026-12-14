import Suite.FranklV22YZB23K7HighUpper
namespace FranklV22YZB23K7ActualHighBlock
open Set FranklV22YZIntervals
open FranklV22YZB23K7HighUpper (pass pass_sound)
open FranklV22YZB23K6CommonCurvature (U)
open FranklV22YZB23K6Reciprocal (R)
open FranklV22YZB23K6ActualQuotient (V w)
open FranklV22YZB21ActualTwoRateFormula (S2)
open FranklV22YZEarlyRawTransfer (sourceS)
def Xb : QInterval := ⟨0.899,0.901⟩
def Qb : QInterval := ⟨0.6499,0.6501⟩
theorem cert : pass Xb Qb=true := by native_decide
theorem actual_K7_high_compact_B45 {q x : ℝ}
    (Q : q∈Icc (0.6499:ℝ) 0.6501) (X : x∈Icc (0.899:ℝ) 0.901) :
    (0.000000047323:ℝ)<S2 sourceS q/sourceS^2-0.000010*w q+
      U q x-w q*V q x/R q x+0.000010*R q x := by
  have QH : Holds Qb q := ⟨by exact_mod_cast Q.1,by exact_mod_cast Q.2⟩
  have XH : Holds Xb x := ⟨by exact_mod_cast X.1,by exact_mod_cast X.2⟩
  exact pass_sound XH QH ⟨by linarith [Q.1],by linarith [Q.2]⟩
    ⟨by linarith [X.1],by linarith [X.2]⟩ (by linarith [Q.2,X.1]) cert
end FranklV22YZB23K7ActualHighBlock
#print axioms FranklV22YZB23K7ActualHighBlock.actual_K7_high_compact_B45
