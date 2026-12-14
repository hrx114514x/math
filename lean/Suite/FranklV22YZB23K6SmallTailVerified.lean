import Suite.FranklV22YZB23K6SmallTailU
import Suite.FranklV22YZB23K6SmallTailV
namespace FranklV22YZB23K6SmallTailVerified
open Set
open FranklV22YZB23K6ActualQuotient (V w)
open FranklV22YZB23K6CommonCurvature (U)
open FranklV22YZB23K6Reciprocal (R)
open FranklV22YZEarlyRawTransfer (sourceS)
open FranklV22YZB21ActualTwoRateFormula (S2)
theorem actual_K6_small_tail_B45 {q x : ℝ} (Q : q∈Icc (0.629:ℝ) 0.700)
    (X : x∈Ioc (0:ℝ) (1/2^28)) :
    (0.000075:ℝ)<S2 sourceS q/sourceS^2-0.000010*w q+
      U q x-w q*V q x/R q x+0.000010*R q x :=
  FranklV22YZB23K6SmallTail.small_tail_scalar_payment Q X
    (FranklV22YZB23K6SmallTailU.actual_small_tail_U Q X)
    (FranklV22YZB23K6SmallTailV.actual_small_tail_V Q X)
end FranklV22YZB23K6SmallTailVerified
#print axioms FranklV22YZB23K6SmallTailVerified.actual_K6_small_tail_B45

