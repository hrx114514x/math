import Suite.FranklS31ActualTileReduction
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace FranklS31CenteredDerivative
open Real Set
open FranklS31FeatureGram
open FranklS31ActualFeatureSeries (V pen rateFeature alpha)
open FranklS31ActualNorm (scale fit)
open FranklV22YZEarlyTangent (A0 A0_derivative)

noncomputable def A0s (x : ℝ) := log (1-x)/x^2
noncomputable def Vs (x : ℝ) := (log (1-x)+x)/x^2

theorem V_derivative {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) : HasDerivAt V (Vs x) x := by
  have H := (A0_derivative x hx).add (hasDerivAt_log hx.1.ne')
  have E : A0 =ᶠ[nhds x] (fun t=>V t-log t) := by
    filter_upwards [eventually_gt_nhds hx.1] with t ht
    rw [FranklS31ActualFeatureSeries.A0_eq_V ht]
    ring
  have G : (fun t=>A0 t+log t) =ᶠ[nhds x] V := by
    filter_upwards [E] with t ht
    rw [ht]
    ring
  convert H.congr_of_eventuallyEq G.symm using 1
  unfold Vs
  field_simp [hx.1.ne']
  ring

noncomputable def featureSlope (x : ℝ) := alpha*A0s (alpha*x)-A0s x

theorem feature_derivative {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    HasDerivAt rateFeature (featureSlope x) x := by
  have hα : alpha∈Ioo (0:ℝ) 1 := by norm_num [alpha,Set.mem_Ioo]
  have hax : alpha*x∈Ioo (0:ℝ) 1 :=
    ⟨mul_pos hα.1 hx.1,(mul_lt_mul_of_pos_left hx.2 hα.1).trans_le (by simpa using hα.2.le)⟩
  have H := ((A0_derivative (alpha*x) hax).comp x ((hasDerivAt_id x).const_mul alpha)).sub
    (A0_derivative x hx)
  convert H.add_const (log alpha) using 1
  unfold featureSlope A0s
  ring

noncomputable def weight (e x y : ℝ) := (e-A0 y)/(A0 x-A0 y)
noncomputable def weightX (e x y : ℝ) := -weight e x y*A0s x/(A0 x-A0 y)
noncomputable def weightY (e x y : ℝ) := -(1-weight e x y)*A0s y/(A0 x-A0 y)

theorem weight_x_derivative (e : ℝ) {x y : ℝ} (hx : x∈Ioo (0:ℝ) 1)
    (hD : A0 x≠A0 y) : HasDerivAt (fun t=>weight e t y) (weightX e x y) x := by
  have H := (hasDerivAt_const x (e-A0 y)).div
    ((A0_derivative x hx).sub_const (A0 y)) (sub_ne_zero.mpr hD)
  convert H using 1
  unfold weightX weight A0s
  field_simp [sub_ne_zero.mpr hD]
  ring

theorem weight_y_derivative (e : ℝ) {x y : ℝ} (hy : y∈Ioo (0:ℝ) 1)
    (hD : A0 x≠A0 y) : HasDerivAt (fun t=>weight e x t) (weightY e x y) y := by
  have D := A0_derivative y hy
  have H := ((hasDerivAt_const y e).sub D).div ((hasDerivAt_const y (A0 x)).sub D)
    (sub_ne_zero.mpr hD)
  convert H using 1
  unfold weightY weight A0s
  field_simp [sub_ne_zero.mpr hD,hy.1.ne']
  ring

/-- One-variable derivative of the paid pair curve, factored exactly
as the centered interval evaluator: one common balance times w',
plus the Gram and feature slopes. -/
theorem pair_curve_derivative
    (w sx sy g u v : ℝ→ℝ) (w' sx' sy' g' u' v' x N ξ fc fixed : ℝ)
    (hw : HasDerivAt w w' x) (hsx : HasDerivAt sx sx' x) (hsy : HasDerivAt sy sy' x)
    (hg : HasDerivAt g g' x) (hu : HasDerivAt u u' x) (hv : HasDerivAt v v' x) :
    HasDerivAt
      (fun t=>fixed+w t*sx t+(1-w t)*sy t+w t*(1-w t)*g t+
        reciprocalPoly N ξ (w t*u t+(1-w t)*v t-fc))
      (w x*sx'+(1-w x)*sy'+w'*(sx x-sy x+(1-2*w x)*g x)+
        w x*(1-w x)*g'+(2*(w x*u x+(1-w x)*v x-fc)/N+ξ)*
          (w x*u'+(1-w x)*v'+w'*(u x-v x))) x := by
  have hwc := (hasDerivAt_const x (1:ℝ)).sub hw
  have hF := ((hw.mul hu).add (hwc.mul hv)).sub_const fc
  have hp := ((hF.pow 2).div_const N).add (hF.const_mul ξ)
  have H := (((hasDerivAt_const x fixed).add (hw.mul hsx)).add (hwc.mul hsy)).add
    ((hw.mul hwc).mul hg)
  convert H.add hp using 1 <;> simp only [reciprocalPoly,Nat.cast_ofNat,Nat.reduceSub,pow_one] <;> ring

noncomputable def penaltySlope (x : ℝ) :=
  -scale*Vs x-∑ j∈Finset.range 9, (fit (j+2):ℝ)*((j:ℝ)+1)*x^j

theorem penalty_derivative {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    HasDerivAt pen (penaltySlope x) x := by
  have h (j : ℕ) : HasDerivAt (fun t : ℝ=>(fit (j+2):ℝ)*t^(j+1))
      ((fit (j+2):ℝ)*((j:ℝ)+1)*x^j) x := by
    convert (((hasDerivAt_id x).pow (j+1)).const_mul (fit (j+2):ℝ)) using 1
    simp only [id_eq,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,mul_one]
    ring
  have H := HasDerivAt.sum (u:=Finset.range 9) (fun j _=>h j)
  have G := ((hasDerivAt_const x (1:ℝ)).sub (V_derivative hx)).const_mul scale
  convert G.sub H using 1
  · ext t
    unfold pen
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ]
    ring
  · unfold penaltySlope
    ring

private theorem square_derivative (x : ℝ) : HasDerivAt (fun t : ℝ=>t*t) (2*x) x := by
  convert (hasDerivAt_id x).mul (hasDerivAt_id x) using 1
  simp only [id_eq]
  ring

private theorem prod_01 {x y : ℝ} (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) :
    x*y∈Ioo (0:ℝ) 1 :=
  ⟨mul_pos hx.1 hy.1,(mul_lt_mul_of_pos_left hy.2 hx.1).trans (by simpa using hx.2)⟩

theorem gram_x_derivative {x y : ℝ} (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) :
    HasDerivAt (fun t=>FranklS31ActualTileReduction.gram t y)
      (2*(x*penaltySlope (x*x)-y*penaltySlope (x*y))) x := by
  have A := (penalty_derivative (prod_01 hx hx)).comp (h:=fun t : ℝ=>t*t) x (square_derivative x)
  have H := (penalty_derivative (prod_01 hx hy)).comp x ((hasDerivAt_id x).mul_const y)
  convert (A.add_const (pen (y*y))).sub (H.const_mul 2) using 1
  ring

theorem gram_y_derivative {x y : ℝ} (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) :
    HasDerivAt (fun t=>FranklS31ActualTileReduction.gram x t)
      (2*(y*penaltySlope (y*y)-x*penaltySlope (x*y))) y := by
  have A := (penalty_derivative (prod_01 hy hy)).comp (h:=fun t : ℝ=>t*t) y (square_derivative y)
  have H := (penalty_derivative (prod_01 hx hy)).comp y ((hasDerivAt_id y).const_mul x)
  convert (A.const_add (pen (x*x))).sub (H.const_mul 2) using 1
  ring

noncomputable def siteD (k x : ℝ) := A0 (x*x)-k
noncomputable def siteDs (x : ℝ) := 2*x*A0s (x*x)
theorem siteD_derivative (k : ℝ) {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    HasDerivAt (siteD k) (siteDs x) x := by
  have H := (A0_derivative (x*x) (prod_01 hx hx)).comp (h:=fun t : ℝ=>t*t) x (square_derivative x)
  convert H.sub_const k using 1
  unfold siteDs A0s
  ring

noncomputable def commonFree (k τ x : ℝ) := 2*τ*sqrt (siteD k x)
noncomputable def commonConstrained (k τ m x : ℝ) := x*siteD k x/m+m*τ^2/x

theorem commonFree_derivative (k τ : ℝ) {x : ℝ} (hx : x∈Ioo (0:ℝ) 1)
    (hD : siteD k x≠0) :
    HasDerivAt (commonFree k τ) (τ*siteDs x/sqrt (siteD k x)) x := by
  have H := ((siteD_derivative k hx).sqrt hD).const_mul (2*τ)
  convert H using 1
  ring

theorem commonConstrained_derivative (k τ m : ℝ) {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    HasDerivAt (commonConstrained k τ m) ((siteD k x+x*siteDs x)/m-m*τ^2/x^2) x := by
  have T := ((hasDerivAt_id x).mul (siteD_derivative k hx)).div_const m
  have U := (hasDerivAt_const x (m*τ^2)).div (hasDerivAt_id x) hx.1.ne'
  convert T.add U using 1
  simp only [id_eq]
  ring

/-- The derivative of the base site. The separate slope parameter is
the exact slope of the chosen free or constrained common branch. -/
theorem site_derivative (M K η m : ℝ) (com : ℝ→ℝ) {x com' : ℝ}
    (hx : x∈Ioo (0:ℝ) 1) (hc : HasDerivAt com com' x) :
    HasDerivAt (fun t=>-2*M*V t-pen (t*t)+K*com t+η*m/t)
      (-2*M*Vs x-2*x*penaltySlope (x*x)+K*com'-η*m/x^2) x := by
  have A := (V_derivative hx).const_mul (-2*M)
  have B := (penalty_derivative (prod_01 hx hx)).comp (h:=fun t : ℝ=>t*t) x (square_derivative x)
  have C := (hasDerivAt_const x (η*m)).div (hasDerivAt_id x) hx.1.ne'
  convert ((A.sub B).add (hc.const_mul K)).add C using 1
  simp only [id_eq]
  ring


noncomputable def extraGain (k δ shift x : ℝ) := δ-shift*sqrt (siteD k x)

noncomputable def commonFreeHinge (k τ m δ shift x : ℝ) :=
  commonFree k τ x+min 0 (extraGain k δ shift x)/m

theorem commonFreeHinge_inactive_derivative (k τ m δ shift : ℝ)
    {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) (hn : siteD k x≠0) (hgain : 0<extraGain k δ shift x) :
    HasDerivAt (commonFreeHinge k τ m δ shift) (τ*siteDs x/sqrt (siteD k x)) x := by
  have dG := (hasDerivAt_const x δ).sub (((siteD_derivative k hx).sqrt hn).const_mul shift)
  have hG : ContinuousAt (extraGain k δ shift) x := dG.continuousAt
  have H : (commonFreeHinge k τ m δ shift) =ᶠ[nhds x] commonFree k τ := by
    filter_upwards [hG.eventually (eventually_gt_nhds hgain)] with t ht
    unfold commonFreeHinge
    rw [min_eq_left ht.le,zero_div,add_zero]
  exact (commonFree_derivative k τ hx hn).congr_of_eventuallyEq H

theorem commonFreeHinge_active_derivative (k τ m δ shift : ℝ)
    {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) (hn : siteD k x≠0) (hgain : extraGain k δ shift x<0) :
    HasDerivAt (commonFreeHinge k τ m δ shift)
      (τ*siteDs x/sqrt (siteD k x)-shift*siteDs x/(2*m*sqrt (siteD k x))) x := by
  have dG := (hasDerivAt_const x δ).sub (((siteD_derivative k hx).sqrt hn).const_mul shift)
  have hG : ContinuousAt (extraGain k δ shift) x := dG.continuousAt
  have H : (commonFreeHinge k τ m δ shift) =ᶠ[nhds x]
      (fun t=>commonFree k τ t+extraGain k δ shift t/m) := by
    filter_upwards [hG.eventually (eventually_lt_nhds hgain)] with t ht
    unfold commonFreeHinge
    rw [min_eq_right ht.le]
  have G := ((commonFree_derivative k τ hx hn).add (dG.div_const m)).congr_of_eventuallyEq H
  convert G using 1
  ring


end FranklS31CenteredDerivative
#print axioms FranklS31CenteredDerivative.V_derivative
#print axioms FranklS31CenteredDerivative.feature_derivative
#print axioms FranklS31CenteredDerivative.weight_x_derivative
#print axioms FranklS31CenteredDerivative.weight_y_derivative
#print axioms FranklS31CenteredDerivative.pair_curve_derivative

#print axioms FranklS31CenteredDerivative.penalty_derivative
#print axioms FranklS31CenteredDerivative.gram_x_derivative
#print axioms FranklS31CenteredDerivative.gram_y_derivative
#print axioms FranklS31CenteredDerivative.site_derivative

#print axioms FranklS31CenteredDerivative.commonFreeHinge_active_derivative
#print axioms FranklS31CenteredDerivative.commonFreeHinge_inactive_derivative
