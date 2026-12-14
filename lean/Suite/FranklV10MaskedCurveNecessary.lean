import Suite.FranklV10MaskedCurveTheorem

namespace FranklV10MaskedCurveNecessary
open FranklV10MaskedCurveOptimizer FranklV10MaskedCurveExtrema FranklV10MaskedCurveProduct
open FranklV10MaskedCurveTheorem FranklV10MaskedKLCoeff FranklV10MaskedConstants
noncomputable section

/-- Necessary bound (14), under the actual maximizing-rate premise.
This is a lower bound for the high-rate deficit and does not exclude a
regular family by itself. -/
theorem curve_necessary_high_rate {n : ℕ} (G : Finset (Binary n))
    (hG : InterClosed G) (hE : emptyWord n∈G) (hF : fullWord n∈G)
    {s t : ℝ} (hs : 0<s) (hs' : s<1) (ht : 0<t) (ht' : t<1)
    (hmax : entropyCurve G (s*t)≤entropyCurve G s) :
    (n:ℝ)*(bitEntropy (s*t)-bitEntropy s)+(1-KLk s t)*deficitCurve G s
      ≤ s*deficitCurve G t := by
  have h := (multiplicative_entropy_curve G hG hE hF hs hs' ht ht').1
  unfold deficitCurve at *
  nlinarith only [h,hmax]

end
end FranklV10MaskedCurveNecessary
#print axioms FranklV10MaskedCurveNecessary.curve_necessary_high_rate
