import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace FranklV22YZLateStieltjesFree
open Real Set

noncomputable def mPow (b x : ℝ) := exp (-b*log x)
noncomputable def apar (b x : ℝ) := (1+b)*x+(1-b)
noncomputable def bpar (b x : ℝ) := (1-b)*x+(1+b)

theorem apar_pos {b x : ℝ} (hb : b∈Ioo (0:ℝ) 1) (hx : 1≤x) : 0<apar b x := by
  unfold apar
  exact add_pos (mul_pos (by linarith [hb.1]) (by linarith)) (sub_pos.mpr hb.2)

theorem bpar_pos {b x : ℝ} (hb : b∈Ioo (0:ℝ) 1) (hx : 1≤x) : 0<bpar b x := by
  unfold bpar
  exact add_pos (mul_pos (sub_pos.mpr hb.2) (by linarith)) (by linarith [hb.1])

private noncomputable def logr (b x : ℝ) := b*log x-log (apar b x)+log (bpar b x)

private theorem logr_deriv {b x : ℝ} (hb : b∈Ioo (0:ℝ) 1) (hx : 1≤x) :
    HasDerivAt (logr b) (b*(1-b^2)*(x-1)^2/(x*apar b x*bpar b x)) x := by
  have x0 : 0<x := by linarith
  have A := (((hasDerivAt_const x (1+b)).mul (hasDerivAt_id x)).add
    (hasDerivAt_const x (1-b))).log (apar_pos hb hx).ne'
  have B := (((hasDerivAt_const x (1-b)).mul (hasDerivAt_id x)).add
    (hasDerivAt_const x (1+b))).log (bpar_pos hb hx).ne'
  have X := (hasDerivAt_const x b).mul (Real.hasDerivAt_log x0.ne')
  have F := (X.sub A).add B
  convert F using 1
  simp only [id_eq,one_mul,mul_one,zero_mul,zero_add,add_zero]
  change b*(1-b^2)*(x-1)^2/(x*apar b x*bpar b x)=b*x⁻¹-(1+b)/apar b x+(1-b)/bpar b x
  have a0 := (apar_pos hb hx).ne'
  have b0 := (bpar_pos hb hx).ne'
  field_simp [x0.ne',a0,b0]
  unfold apar bpar
  ring

/-- The strict comparison underlying the true [S28] channel curvature. -/
theorem power_affine_ratio_strict {b x : ℝ} (hb : b∈Ioo (0:ℝ) 1) (hx : 1<x) :
    apar b x*mPow b x<bpar b x := by
  have S : StrictMonoOn (logr b) (Ici 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 1)
    · exact fun y hy => (logr_deriv hb hy).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      have HY : (1:ℝ)<y := hy
      rw [(logr_deriv hb HY.le).deriv]
      have B : 0<1-b^2 := by nlinarith [mul_pos (sub_pos.mpr hb.2) (show 0<1+b by linarith [hb.1])]
      exact div_pos (mul_pos (mul_pos hb.1 B) (sq_pos_of_pos (sub_pos.mpr hy)))
        (mul_pos (mul_pos (zero_lt_one.trans HY) (apar_pos hb HY.le)) (bpar_pos hb HY.le))
  have at1 : logr b 1=0 := by
    unfold logr apar bpar
    have A : (1+b)*1+(1-b)=2 := by ring
    have B : (1-b)*1+(1+b)=2 := by ring
    rw [A,B,log_one]
    ring
  have R := S (show (1:ℝ)∈Ici 1 from Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx
  rw [at1] at R
  by_contra! C
  have U := strictMonoOn_log.monotoneOn
    (show bpar b x∈Ioi 0 from bpar_pos hb hx.le)
    (show apar b x*mPow b x∈Ioi 0 from mul_pos (apar_pos hb hx.le) (exp_pos _)) C
  unfold mPow at U
  rw [log_mul (apar_pos hb hx.le).ne' (exp_pos _).ne',log_exp] at U
  unfold logr at R
  linarith

noncomputable def den (b x : ℝ) := 1-mPow b x
noncomputable def D1 (b x : ℝ) := b*mPow b x/x
noncomputable def D2 (b x : ℝ) := -b*(b+1)*mPow b x/x^2
noncomputable def curve (b x : ℝ) := (x-1)/den b x
noncomputable def curveSlope (b x : ℝ) := (den b x-(x-1)*D1 b x)/(den b x)^2
noncomputable def curveCurv (b x : ℝ) :=
  b*mPow b x*(apar b x*mPow b x-bpar b x)/(x^2*(den b x)^3)

private theorem pow_deriv {b x : ℝ} (hx : 0<x) :
    HasDerivAt (mPow b) (-b*mPow b x/x) x := by
  have H := ((hasDerivAt_const x (-b)).mul (hasDerivAt_log hx.ne')).exp
  convert H using 1
  unfold mPow
  ring

private theorem den_deriv {b x : ℝ} (hx : 0<x) : HasDerivAt (den b) (D1 b x) x := by
  have H := (hasDerivAt_const x 1).sub (pow_deriv (b:=b) hx)
  convert H using 1
  unfold D1
  ring

private theorem d1_deriv {b x : ℝ} (hx : 0<x) : HasDerivAt (D1 b) (D2 b x) x := by
  have H := ((hasDerivAt_const x b).mul (pow_deriv (b:=b) hx)).div (hasDerivAt_id x) hx.ne'
  convert H using 1
  unfold D2
  simp only [id_eq,zero_mul,zero_add,mul_one]
  field_simp [hx.ne']
  ring

private theorem den_pos {b x : ℝ} (hb : 0<b) (hx : 1<x) : 0<den b x := by
  unfold den mPow
  apply sub_pos.mpr
  rw [← exp_zero]
  exact (exp_lt_exp).2 (mul_neg_of_neg_of_pos (neg_neg_of_pos hb) (log_pos hx))

theorem curve_deriv {b x : ℝ} (hb : b∈Ioo (0:ℝ) 1) (hx : 1<x) :
    HasDerivAt (curve b) (curveSlope b x) x := by
  have H := ((hasDerivAt_id x).sub (hasDerivAt_const x 1)).div (den_deriv (b:=b) (by linarith))
    (den_pos hb.1 hx).ne'
  simpa only [curveSlope, id_eq, sub_zero, one_mul] using H

theorem curveSlope_deriv {b x : ℝ} (hb : b∈Ioo (0:ℝ) 1) (hx : 1<x) :
    HasDerivAt (curveSlope b) (curveCurv b x) x := by
  have X : 0<x := by linarith
  have D : den b x≠0 := (den_pos hb.1 hx).ne'
  have U := (hasDerivAt_id x).sub (hasDerivAt_const x 1)
  have F := den_deriv (b:=b) X
  have N := F.sub (U.mul (d1_deriv (b:=b) X))
  have Z := (F.pow 2)
  have H := N.div Z (pow_ne_zero 2 D)
  convert H using 1
  unfold curveCurv D1 D2 apar bpar
  simp only [id_eq,sub_zero,one_mul]
  field_simp [X.ne',D]
  unfold den
  ring

theorem original_S28_curveCurv_negative {b x : ℝ} (hb : b∈Ioo (0:ℝ) 1) (hx : 1<x) :
    curveCurv b x<0 := by
  unfold curveCurv
  apply div_neg_of_neg_of_pos
  · exact mul_neg_of_pos_of_neg (mul_pos hb.1 (exp_pos _))
      (sub_neg.mpr (power_affine_ratio_strict hb hx))
  · exact mul_pos (sq_pos_of_pos (by linarith)) (pow_pos (den_pos hb.1 hx) _)

theorem true_S28_curve_strictly_concave {b : ℝ} (hb : b∈Ioo (0:ℝ) 1) :
    StrictConcaveOn ℝ (Ioi 1) (curve b) := by
  have C : ContinuousOn (curve b) (Ioi 1) := fun x hx =>
    (curve_deriv hb hx).continuousAt.continuousWithinAt
  apply strictConcaveOn_of_deriv2_neg (convex_Ioi _) C
  intro x hx
  rw [interior_Ioi] at hx
  change deriv (deriv (curve b)) x<0
  have H : deriv (curve b) =ᶠ[nhds x] curveSlope b :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy=>(curve_deriv hb hy).deriv
  rw [H.deriv_eq,(curveSlope_deriv hb hx).deriv]
  exact original_S28_curveCurv_negative hb hx

end FranklV22YZLateStieltjesFree
#print axioms FranklV22YZLateStieltjesFree.original_S28_curveCurv_negative
#print axioms FranklV22YZLateStieltjesFree.curveSlope_deriv

#print axioms FranklV22YZLateStieltjesFree.true_S28_curve_strictly_concave
