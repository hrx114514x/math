import Suite.FranklV10MaskedCurveTheorem

namespace FranklV10MaskedCurveSymmetric
open FranklV10MaskedCurveOptimizer FranklV10MaskedCurveExtrema FranklV10MaskedCurveProduct
open FranklV10MaskedCurveTheorem FranklV10MaskedKLCoeff
noncomputable section

/-- The exact smaller of the two ordered multiplicative deficit bounds. -/
theorem multiplicative_entropy_curve_min {n : ℕ} (G : Finset (Binary n)) (hG : InterClosed G)
    (hE : emptyWord n∈G) (hF : fullWord n∈G)
    {s t : ℝ} (hs : 0<s) (hs' : s<1) (ht : 0<t) (ht' : t<1) :
    deficitCurve G (s*t)≤ min
      (KLk s t*deficitCurve G s+s*deficitCurve G t)
      (KLk t s*deficitCurve G t+t*deficitCurve G s) := by
  apply le_min
  · exact (multiplicative_entropy_curve G hG hE hF hs hs' ht ht').1
  · rw [mul_comm s t]
    exact (multiplicative_entropy_curve G hG hE hF ht ht' hs hs').1

end
end FranklV10MaskedCurveSymmetric
#print axioms FranklV10MaskedCurveSymmetric.multiplicative_entropy_curve_min
