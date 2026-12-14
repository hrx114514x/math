import Suite.FranklV10MaskedBase

namespace FranklV10MaskedInfoConvex
open Set Real FranklV10Coupling FranklV10MaskedConstants FranklV10MaskedCurvature FranklV10MaskedBase
noncomputable section

/-- Exact derivative of the first derivative of h(s*x)-h(x).
The denominator includes a factor x, absent in the displayed formula
in the supplied draft. -/
theorem info_curvature_exact {s x : ℝ} (hs : 0<s) (hs' : s≤1) (hx : 0<x) (hx' : x<1) :
    HasDerivAt (fun t => s*entropySlope (s*t)-entropySlope t)
      ((1-s)/(x*(1-x)*(1-s*x))) x := by
  have hsx := mul_pos hs hx
  have hsx' : s*x<1 := (mul_le_of_le_one_left hx.le hs').trans_lt hx'
  have hlin : HasDerivAt (fun t : ℝ => s*t) s x := by simpa using (hasDerivAt_id x).const_mul s
  have hh := (((entropySlope_deriv hsx hsx').comp x hlin).const_mul s).sub (entropySlope_deriv hx hx')
  have he : s*(-(1/(s*x*(1-s*x)))*s) - -(1/(x*(1-x)))=(1-s)/(x*(1-x)*(1-s*x)) := by
    field_simp [hs.ne',hx.ne',(sub_pos.mpr hx').ne',(sub_pos.mpr hsx').ne'] <;> ring
  rw [he] at hh
  exact hh

theorem printed_curvature_counterexample :
    (1-(1/2:ℝ))/((1/2)*(1-1/2)*(1-(1/2)*(1/2))) ≠
      (1-(1/2:ℝ))/((1-1/2)*(1-(1/2)*(1/2))) := by
  norm_num

/-- The exact one-copy information-chain integrand of §6 is convex on
the closed unit interval; it has the stated curvature in the interior. -/
theorem info_integrand_convex {s : ℝ} (hs : 0≤s) (hs' : s≤1) :
    ConvexOn ℝ (Icc 0 1) (fun x => bitEntropy (s*x)-bitEntropy x) := by
  by_cases hs₀ : s=0
  · subst s
    have hzero : bitEntropy 0=0 := by simp [bitEntropy,entropyTerm,log_one]
    simpa only [zero_mul,hzero,zero_sub] using bit_entropy_concave.neg
  have hsp : 0<s := lt_of_le_of_ne hs (Ne.symm hs₀)
  let D := fun x : ℝ => s*entropySlope (s*x)-entropySlope x
  let C := fun x : ℝ => (1-s)/(x*(1-x)*(1-s*x))
  have hbit : Continuous bitEntropy :=
    entropyTerm_continuous.add (entropyTerm_continuous.comp (continuous_const.sub continuous_id))
  have hfc : Continuous (fun x : ℝ => bitEntropy (s*x)-bitEntropy x) :=
    (hbit.comp (continuous_const.mul continuous_id)).sub hbit
  apply convexOn_of_hasDerivWithinAt2_nonneg (f' := D) (f'' := C) (convex_Icc (0:ℝ) 1) hfc.continuousOn
  · rw [interior_Icc]
    intro x hx
    have hsx := mul_pos hsp hx.1
    have hsx' : s*x<1 := (mul_le_of_le_one_left hx.1.le hs').trans_lt hx.2
    have hlin : HasDerivAt (fun t : ℝ => s*t) s x := by simpa using (hasDerivAt_id x).const_mul s
    have hh := ((bitEntropy_deriv hsx hsx').comp x hlin).sub (bitEntropy_deriv hx.1 hx.2)
    have he : entropySlope (s*x)*s-entropySlope x=D x := by unfold D; ring
    rw [he] at hh
    exact hh.hasDerivWithinAt
  · rw [interior_Icc]
    intro x hx
    have hsx := mul_pos hsp hx.1
    have hsx' : s*x<1 := (mul_le_of_le_one_left hx.1.le hs').trans_lt hx.2
    have hlin : HasDerivAt (fun t : ℝ => s*t) s x := by simpa using (hasDerivAt_id x).const_mul s
    have hh := (((entropySlope_deriv hsx hsx').comp x hlin).const_mul s).sub (entropySlope_deriv hx.1 hx.2)
    have he : s*(-(1/(s*x*(1-s*x)))*s) - -(1/(x*(1-x)))=C x := by
      unfold C
      field_simp [hsp.ne',hx.1.ne',(sub_pos.mpr hx.2).ne',(sub_pos.mpr hsx').ne'] <;> ring
    rw [he] at hh
    exact hh.hasDerivWithinAt
  · rw [interior_Icc]
    intro x hx
    have hsx' : s*x<1 := (mul_le_of_le_one_left hx.1.le hs').trans_lt hx.2
    exact div_nonneg (sub_nonneg.mpr hs') (mul_nonneg (mul_nonneg hx.1.le (sub_pos.mpr hx.2).le) (sub_pos.mpr hsx').le)

end
end FranklV10MaskedInfoConvex
#print axioms FranklV10MaskedInfoConvex.info_integrand_convex
#print axioms FranklV10MaskedInfoConvex.info_curvature_exact
#print axioms FranklV10MaskedInfoConvex.printed_curvature_counterexample
