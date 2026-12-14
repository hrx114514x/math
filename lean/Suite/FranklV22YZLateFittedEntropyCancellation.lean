import Suite.FranklV22YZLateActualBivariateRateCenter

namespace FranklV22YZLateFittedEntropyCancellation
open Real Set
open FranklV22YZEarlyTangent (A0)
open FranklV22YZLateActualPairDerivative (weight coordDerivative)
open FranklV22YZLateActualBivariateRateCenter (F rateDy exact_rate_dy)

theorem exact_weight_entropy_fit {qcoord x y : ℝ} (sep : A0 x≠A0 y) :
    weight qcoord x y*A0 x+(1-weight qcoord x y)*A0 y=qcoord := by
  unfold weight
  field_simp [sub_ne_zero.mpr sep]
  <;> ring

/-- The entropy price is exactly constant in the fitted coordinate,
regardless of which profile or q endpoint supplies the parameters. -/
theorem fitted_price_is_constant {a b base β x y : ℝ} {s : ℝ→ℝ} (sep : A0 x≠A0 y) :
    F a b base (fun t=>s t-β*A0 t) x y = F a b base s x y-β*b := by
  have E := exact_weight_entropy_fit (qcoord:=b) sep
  unfold F FranklV22YZLateOuterPairBoxes.bend
  linear_combination -β*E

theorem fitted_y_slope_cancels_entropy {a b β x y dy : ℝ} {s : ℝ→ℝ}
    (sep : A0 x≠A0 y) :
    rateDy a b (fun t=>s t-β*A0 t) x y (dy-β*coordDerivative y) =
      rateDy a b s x y dy := by
  unfold rateDy
  field_simp [sub_ne_zero.mpr sep]
  <;> ring

theorem actual_fitted_price_derivative_y {a b base β x y dy : ℝ} {s : ℝ→ℝ}
    (X : x∈Ioc (0:ℝ) 1) (Y : y∈Ioo (0:ℝ) 1) (sep : A0 x≠A0 y)
    (S : HasDerivAt s dy y) (E : HasDerivAt A0 (coordDerivative y) y) :
    HasDerivAt (F a b base (fun t=>s t-β*A0 t) x) (rateDy a b s x y dy) y := by
  have P := exact_rate_dy (a:=a) (coord:=b) (base:=base) X Y sep (S.sub (E.const_mul β))
  rwa [fitted_y_slope_cancels_entropy sep] at P

end FranklV22YZLateFittedEntropyCancellation
#print axioms FranklV22YZLateFittedEntropyCancellation.fitted_price_is_constant
#print axioms FranklV22YZLateFittedEntropyCancellation.fitted_y_slope_cancels_entropy
#print axioms FranklV22YZLateFittedEntropyCancellation.actual_fitted_price_derivative_y
