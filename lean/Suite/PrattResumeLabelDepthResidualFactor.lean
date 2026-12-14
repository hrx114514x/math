import Suite.PrattResumeLabelDepthIntegratingFactor
namespace Pratt
open MeasureTheory Filter Set
open scoped Interval
noncomputable section
set_option maxHeartbeats 600000

theorem pratt_label_depth_residual_factor
    (A E : ℝ→ℂ) (z : ℂ) {R u : ℝ} (hR : 0<R) (hu : R≤u)
    (hA : ContinuousOn A (Icc R u))
    (hD : ∀ t∈Ioo R u,HasDerivWithinAt A (z*A t/(t:ℂ)+E t) (Ioi t) t)
    (hInt : IntervalIntegrable (fun t=>prattLabelDepthFactor (-z) t*E t) volume R u) :
    A u=prattLabelDepthFactor z u*
      (prattLabelDepthFactor (-z) R*A R+
        ∫ t in R..u,prattLabelDepthFactor (-z) t*E t) := by
  let W := prattLabelDepthFactor (-z)
  let Q := prattLabelDepthFactor z u
  have hW : ContinuousOn W (Icc R u) := by
    intro t ht
    exact (pratt_label_depth_factor_derivative (-z) t (hR.trans_le ht.1)).continuousAt.continuousWithinAt
  have hD' (t : ℝ) (ht : t∈Ioo R u) :
      HasDerivWithinAt (fun v=>W v*A v) (W t*E t) (Ioi t) t := by
    have hw := (pratt_label_depth_factor_derivative (-z) t (hR.trans ht.1)).hasDerivWithinAt (s:=Ioi t)
    convert hw.mul (hD t ht) using 1
    unfold W
    ring
  have hJ := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hu (hW.mul hA) hD' hInt
  have hInv : Q*W u=1 := by
    unfold Q W prattLabelDepthFactor
    rw [←Complex.exp_add,show z*(Real.log u:ℂ)+(-z)*(Real.log u:ℂ)=0 by ring,Complex.exp_zero]
  change A u=Q*(W R*A R+(∫ t in R..u,W t*E t))
  change (∫ t in R..u,W t*E t)=W u*A u-W R*A R at hJ
  rw [hJ,show W R*A R+(W u*A u-W R*A R)=W u*A u by ring,←mul_assoc,hInv,one_mul]

#print axioms pratt_label_depth_residual_factor
end
end Pratt
