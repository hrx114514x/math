import Suite.FranklS31CenteredDerivative

namespace FranklS31CenteredDerivative
open Set
open FranklS31FeatureGram
open FranklS31ActualFeatureSeries (rateFeature)
open FranklS31ActualTileReduction (gram)
open FranklV22YZEarlyTangent (A0)

noncomputable def pairScore (fixed e N ξ fc : ℝ) (sx sy : ℝ→ℝ) (x y : ℝ) :=
  let w := weight e x y
  fixed+w*sx x+(1-w)*sy y+w*(1-w)*gram x y+
    reciprocalPoly N ξ (w*rateFeature x+(1-w)*rateFeature y-fc)

noncomputable def partialX (e N ξ fc : ℝ) (sx sy ds : ℝ→ℝ) (x y : ℝ) :=
  let w := weight e x y
  let wx := weightX e x y
  let g := gram x y
  let f := w*rateFeature x+(1-w)*rateFeature y
  w*ds x+wx*(sx x-sy y+(1-2*w)*g)+
    w*(1-w)*(2*(x*penaltySlope (x*x)-y*penaltySlope (x*y)))+
    (2*(f-fc)/N+ξ)*(w*featureSlope x+wx*(rateFeature x-rateFeature y))

noncomputable def partialY (e N ξ fc : ℝ) (sx sy ds : ℝ→ℝ) (x y : ℝ) :=
  let w := weight e x y
  let wy := weightY e x y
  let g := gram x y
  let f := w*rateFeature x+(1-w)*rateFeature y
  (1-w)*ds y+wy*(sx x-sy y+(1-2*w)*g)+
    w*(1-w)*(2*(y*penaltySlope (y*y)-x*penaltySlope (x*y)))+
    (2*(f-fc)/N+ξ)*((1-w)*featureSlope y+wy*(rateFeature x-rateFeature y))

theorem pair_x_derivative (fixed e N ξ fc : ℝ) (sx sy ds : ℝ→ℝ) {x y : ℝ}
    (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) (hD : A0 x≠A0 y)
    (hS : HasDerivAt sx (ds x) x) :
    HasDerivAt (fun t=>pairScore fixed e N ξ fc sx sy t y) (partialX e N ξ fc sx sy ds x y) x := by
  have H := pair_curve_derivative
    (fun t=>weight e t y) sx (fun _=>sy y) (fun t=>gram t y) rateFeature (fun _=>rateFeature y)
    _ _ _ _ _ _ x N ξ fc fixed
    (weight_x_derivative e hx hD) hS (hasDerivAt_const x (sy y))
    (gram_x_derivative hx hy) (feature_derivative hx) (hasDerivAt_const x (rateFeature y))
  convert H using 1
  unfold partialX
  ring

theorem pair_y_derivative (fixed e N ξ fc : ℝ) (sx sy ds : ℝ→ℝ) {x y : ℝ}
    (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) (hD : A0 x≠A0 y)
    (hS : HasDerivAt sy (ds y) y) :
    HasDerivAt (pairScore fixed e N ξ fc sx sy x) (partialY e N ξ fc sx sy ds x y) y := by
  have H := pair_curve_derivative
    (fun t=>weight e x t) (fun _=>sx x) sy (fun t=>gram x t) (fun _=>rateFeature x) rateFeature
    _ _ _ _ _ _ y N ξ fc fixed
    (weight_y_derivative e hy hD) (hasDerivAt_const y (sx x)) hS
    (gram_y_derivative hx hy) (hasDerivAt_const y (rateFeature x)) (feature_derivative hy)
  convert H using 1
  unfold partialY
  ring

end FranklS31CenteredDerivative
#print axioms FranklS31CenteredDerivative.pair_x_derivative
#print axioms FranklS31CenteredDerivative.pair_y_derivative
