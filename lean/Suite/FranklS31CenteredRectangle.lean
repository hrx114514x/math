import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace FranklS31CenteredRectangle
open Real Set

/-- One-dimensional exact mean-value increment on a closed interval
with either displacement sign and the coincident-endpoint case. -/
theorem membrane_secant {F L : ℝ→ℝ} {a b x c : ℝ} (hx : x∈Icc a b) (hc : c∈Icc a b)
    (hd : ∀ t∈Icc a b,HasDerivAt F (L t) t) :
    ∃ u∈Icc a b,F x-F c=L u*(x-c) := by
  rcases lt_trichotomy c x with H|H|H
  · have hsub : Icc c x ⊆ Icc a b := Icc_subset_Icc hc.1 hx.2
    have hC : ContinuousOn F (Icc c x) := fun t ht=>(hd t (hsub ht)).continuousAt.continuousWithinAt
    have hD : DifferentiableOn ℝ F (Ioo c x) := fun t ht=>
      (hd t (hsub (Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt
    obtain ⟨u,hu,he⟩ := exists_deriv_eq_slope F H hC hD
    have hU := hsub (Ioo_subset_Icc_self hu)
    rw [(hd u hU).deriv] at he
    exact ⟨u,hU,((eq_div_iff (sub_ne_zero.mpr H.ne')).mp he).symm⟩
  · subst x
    exact ⟨c,hc,by ring⟩
  · have hsub : Icc x c ⊆ Icc a b := Icc_subset_Icc hx.1 hc.2
    have hC : ContinuousOn F (Icc x c) := fun t ht=>(hd t (hsub ht)).continuousAt.continuousWithinAt
    have hD : DifferentiableOn ℝ F (Ioo x c) := fun t ht=>
      (hd t (hsub (Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt
    obtain ⟨u,hu,he⟩ := exists_deriv_eq_slope F H hC hD
    have hU := hsub (Ioo_subset_Icc_self hu)
    rw [(hd u hU).deriv] at he
    have hh := (eq_div_iff (sub_ne_zero.mpr H.ne')).mp he
    exact ⟨u,hU,by linarith only [hh]⟩

/-- Exact centered expansion with the two partials at genuine points
of the rectangle. Suitable for independent interval bounds on each
partial and each displacement, including either displacement sign. -/
theorem centered_rectangle_identity (F Dx Dy : ℝ→ℝ→ℝ) {a b c d x y x₀ y₀ : ℝ}
    (hx : x∈Icc a b) (hy : y∈Icc c d) (hx₀ : x₀∈Icc a b) (hy₀ : y₀∈Icc c d)
    (hDx : ∀ u∈Icc a b,∀ v∈Icc c d,HasDerivAt (fun t=>F t v) (Dx u v) u)
    (hDy : ∀ u∈Icc a b,∀ v∈Icc c d,HasDerivAt (F u) (Dy u v) v) :
    ∃ u∈Icc a b,∃ v∈Icc c d,
      F x y=F x₀ y₀+Dx u y*(x-x₀)+Dy x₀ v*(y-y₀) := by
  obtain ⟨u,hu,H⟩ := membrane_secant hx hx₀ (fun t ht=>hDx t ht y hy)
  obtain ⟨v,hv,K⟩ := membrane_secant hy hy₀ (fun t ht=>hDy x₀ hx₀ t ht)
  exact ⟨u,hu,v,hv,by linarith only [H,K]⟩

/-- Centered whole-rectangle lower bound. Forms the correct
multiplication enclosure without presuming a gradient sign. -/
theorem centered_rectangle_floor (F Dx Dy : ℝ→ℝ→ℝ) {a b c d x y x₀ y₀ loX hiX loY hiY M L : ℝ}
    (hx : x∈Icc a b) (hy : y∈Icc c d) (hx₀ : x₀∈Icc a b) (hy₀ : y₀∈Icc c d)
    (hDx : ∀ u∈Icc a b,∀ v∈Icc c d,HasDerivAt (fun t=>F t v) (Dx u v) u)
    (hDy : ∀ u∈Icc a b,∀ v∈Icc c d,HasDerivAt (F u) (Dy u v) v)
    (iDx : ∀ u∈Icc a b,∀ v∈Icc c d,Dx u v∈Icc loX hiX)
    (iDy : ∀ u∈Icc a b,∀ v∈Icc c d,Dy u v∈Icc loY hiY)
    (hCenter : M≤F x₀ y₀)
    (hfloor : L≤M+
      min (min (loX*(a-x₀)) (loX*(b-x₀))) (min (hiX*(a-x₀)) (hiX*(b-x₀)))+
      min (min (loY*(c-y₀)) (loY*(d-y₀))) (min (hiY*(c-y₀)) (hiY*(d-y₀)))) :
    L≤F x y := by
  have prodlow (l h a b u v : ℝ) (hu : u∈Icc l h) (hv : v∈Icc a b) :
      min (min (l*a) (l*b)) (min (h*a) (h*b))≤u*v := by
    have H (t : ℝ) : min (t*a) (t*b)≤t*v := by
      by_cases ht : 0≤t
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hv.1 ht)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hv.2 (le_of_not_ge ht))
    by_cases hv' : 0≤v
    · exact (min_le_left _ _).trans ((H l).trans (mul_le_mul_of_nonneg_right hu.1 hv'))
    · exact (min_le_right _ _).trans ((H h).trans (mul_le_mul_of_nonpos_right hu.2 (le_of_not_ge hv')))
  obtain ⟨u,hu,v,hv,he⟩ := centered_rectangle_identity F Dx Dy hx hy hx₀ hy₀ hDx hDy
  have px := prodlow loX hiX (a-x₀) (b-x₀) (Dx u y) (x-x₀)
    (iDx u hu y hy) ⟨sub_le_sub_right hx.1 _,sub_le_sub_right hx.2 _⟩
  have py := prodlow loY hiY (c-y₀) (d-y₀) (Dy x₀ v) (y-y₀)
    (iDy x₀ hx₀ v hv) ⟨sub_le_sub_right hy.1 _,sub_le_sub_right hy.2 _⟩
  linarith only [px,py,he,hCenter,hfloor]

end FranklS31CenteredRectangle
#print axioms FranklS31CenteredRectangle.centered_rectangle_identity
#print axioms FranklS31CenteredRectangle.centered_rectangle_floor
