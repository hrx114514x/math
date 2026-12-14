import Suite.FranklV22YZEarlyCountCurvature
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace FranklV22YZB18SharpDisplacement
open Real Set FranklV22YZEarlyCountCurvature

noncomputable def coeff (x : ℝ) := √x/(-log (1-x))
noncomputable def gap (x v : ℝ) := coeff x*KL v x-2*(√x+(v-x)/(2*√x)-√v)
noncomputable def first (x v : ℝ) :=
  coeff x*((log v-log x)-(log (1-v)-log (1-x)))-1/√x+1/√v

theorem gap_continuous (x : ℝ) : Continuous (gap x) := by
  have K : Continuous (fun v=>KL v x) := by
    have L : (fun v=>KL v x) = (fun v=>v*log v-v*log x+
        ((1-v)*log (1-v)-(1-v)*log (1-x))) := by
      funext v
      unfold KL
      ring
    rw [L]
    exact (continuous_mul_log.sub (continuous_id.mul continuous_const)).add
      ((continuous_mul_log.comp (continuous_const.sub continuous_id)).sub
        ((continuous_const.sub continuous_id).mul continuous_const))
  unfold gap
  exact (continuous_const.mul K).sub (continuous_const.mul
    ((continuous_const.add ((continuous_id.sub continuous_const).div_const _)).sub continuous_sqrt))

theorem gap_deriv {x v : ℝ} (X : x∈Ioo (0:ℝ) 1) (V : v∈Ioo (0:ℝ) 1) :
    HasDerivAt (gap x) (first x v) v := by
  have K := (KL_affine_deriv (hasDerivAt_id v) (hasDerivAt_const v x) V X).const_mul (coeff x)
  have T := ((hasDerivAt_const v (√x)).add
    (((hasDerivAt_id v).sub_const x).div_const (2*√x))).sub (hasDerivAt_sqrt V.1.ne')
  convert K.sub (T.const_mul 2) using 1
  unfold first K₁
  simp only [one_mul,zero_mul,sub_zero,zero_add]
  field_simp [(sqrt_pos.2 X.1).ne', (sqrt_pos.2 V.1).ne']
  <;> ring

theorem first_deriv {x v : ℝ} (V : v∈Ioo (0:ℝ) 1) :
    HasDerivAt (first x)
      ((2*coeff x*√v-(1-v))/(2*√v*v*(1-v))) v := by
  have V0 := V.1.ne'
  have V1 := (sub_pos.mpr V.2).ne'
  have Sv := (sqrt_pos.2 V.1).ne'
  have H := ((((hasDerivAt_id v).log V0).sub_const (log x)).sub
    ((((hasDerivAt_const v (1:ℝ)).sub (hasDerivAt_id v)).log V1).sub_const (log (1-x)))).const_mul (coeff x)
  have J := (hasDerivAt_const v (1:ℝ)).div (hasDerivAt_sqrt V0) Sv
  convert (H.sub_const (1/√x)).add J using 1
  field_simp [V0,V1,Sv]
  rw [sq_sqrt V.1.le]
  ring

theorem gap_second {x v : ℝ} (X : x∈Ioo (0:ℝ) 1) (V : v∈Ioo (0:ℝ) 1) :
    HasDerivAt (deriv (gap x))
      ((2*coeff x*√v-(1-v))/(2*√v*v*(1-v))) v := by
  apply (first_deriv V).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds V.1 V.2] with y Y
  exact (gap_deriv X Y).deriv

theorem gap_zero {x : ℝ} (X : x∈Ioo (0:ℝ) 1) : gap x 0=0 := by
  have U := (sqrt_pos.2 X.1).ne'
  have L : -log (1-x) ≠ 0 := (neg_pos.mpr (log_neg (sub_pos.mpr X.2) (by linarith [X.1]))).ne'
  unfold gap coeff KL
  simp only [zero_mul,sub_zero,zero_sub,one_mul,log_one,zero_add,sqrt_zero]
  have L' : log (1-x) ≠ 0 := neg_ne_zero.mp L
  field_simp [L,L',U]
  nlinarith only [sq_sqrt X.1.le]

/-- Literal S36 equation (2), including v=0 and v=1. -/
theorem actual_S36_sharp_tangent {x v : ℝ} (X : x∈Ioo (0:ℝ) 1) (V : v∈Icc (0:ℝ) 1) :
    2*(√x+(v-x)/(2*√x)-√v) ≤ coeff x*KL v x := by
  have L : 0 < -log (1-x) := neg_pos.mpr (log_neg (sub_pos.mpr X.2) (by linarith [X.1]))
  have C : 0 < coeff x := div_pos (sqrt_pos.2 X.1) L
  let t := √((coeff x)^2+1)-coeff x
  let w := t^2
  have T : 0 < t := by
    unfold t
    apply sub_pos.mpr
    calc
      coeff x = √((coeff x)^2) := (sqrt_sq C.le).symm
      _ < _ := sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have Wsq : √w=t := sqrt_sq T.le
  have W0 : 0 < w := sq_pos_of_pos T
  have Wedge : 2*coeff x*√w-(1-w)=0 := by
    rw [Wsq]
    dsimp [w,t]
    nlinarith only [sq_sqrt (show 0≤coeff x^2+1 by positivity)]
  have Mono : Monotone (fun z : ℝ=>2*coeff x*√z-(1-z)) := by
    intro a b ab
    change 2*coeff x*√a-(1-a) ≤ 2*coeff x*√b-(1-b)
    have S := mul_le_mul_of_nonneg_left (sqrt_le_sqrt ab) (show 0≤2*coeff x by positivity)
    linarith only [S,ab]
  have WX : w ≤ x := by
    have LOG := one_sub_inv_le_log_of_pos (show 0<1-x from sub_pos.mpr X.2)
    have NZ := sub_pos.mpr X.2
    have A : (-log (1-x))*(1-x) ≤ x := by
      have H := mul_le_mul_of_nonneg_right LOG NZ.le
      rw [sub_mul,one_mul,inv_mul_cancel₀ NZ.ne'] at H
      linarith only [H]
    have P : 0 < 2*coeff x*√x-(1-x) := by
      unfold coeff
      have HH : (1-x)*(-log (1-x)) < 2*√x*√x := by
        nlinarith only [A,X.1,sq_sqrt X.1.le]
      have Z : (1-x) < 2*√x*√x/(-log (1-x)) := (lt_div_iff₀ L).mpr HH
      have Q : 2*(√x/(-log (1-x)))*√x = 2*√x*√x/(-log (1-x)) := by ring
      rw [Q]
      exact sub_pos.mpr Z
    by_contra N
    have hn : x≤w := (lt_of_not_ge N).le
    have H := Mono hn
    change 2*coeff x*√x-(1-x) ≤ 2*coeff x*√w-(1-w) at H
    linarith only [P,H,Wedge]
  have curvature (u : ℝ) (U : u∈Ioo (0:ℝ) 1) :
      deriv^[2] (gap x) u = (2*coeff x*√u-(1-u))/(2*√u*u*(1-u)) :=
    (gap_second X U).deriv
  have CONV : ConvexOn ℝ (Icc w 1) (gap x) := by
    apply convexOn_of_deriv2_nonneg (convex_Icc _ _) (gap_continuous x).continuousOn
    · rw [interior_Icc]
      exact fun u U=>(gap_deriv X ⟨W0.trans U.1,U.2⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      exact fun u U=>(gap_second X ⟨W0.trans U.1,U.2⟩).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro u U
    have H := Mono U.1.le
    change 2*coeff x*√w-(1-w) ≤ 2*coeff x*√u-(1-u) at H
    rw [Wedge] at H
    rw [curvature u ⟨W0.trans U.1,U.2⟩]
    exact div_nonneg H (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sqrt_nonneg _)) (W0.trans U.1).le) (sub_nonneg.mpr U.2.le))
  have CONC : ConcaveOn ℝ (Icc 0 w) (gap x) := by
    apply concaveOn_of_deriv2_nonpos (convex_Icc _ _) (gap_continuous x).continuousOn
    · rw [interior_Icc]
      exact fun u U=>(gap_deriv X ⟨U.1,U.2.trans_le (WX.trans X.2.le)⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      exact fun u U=>(gap_second X ⟨U.1,U.2.trans_le (WX.trans X.2.le)⟩).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro u U
    have H := Mono U.2.le
    change 2*coeff x*√u-(1-u) ≤ 2*coeff x*√w-(1-w) at H
    rw [Wedge] at H
    have u1 := U.2.trans_le (WX.trans X.2.le)
    rw [curvature u ⟨U.1,u1⟩]
    exact div_nonpos_of_nonpos_of_nonneg H (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sqrt_nonneg _)) U.1.le) (sub_nonneg.mpr u1.le))
  have GX : gap x x = 0 := by simp [gap,KL]
  have DX : HasDerivAt (gap x) 0 x := by
    simpa [first] using gap_deriv X X
  have Above (y : ℝ) (Y : y∈Icc w 1) : 0 ≤ gap x y := by
    rcases lt_trichotomy x y with H|H|H
    · have Q := CONV.le_slope_of_hasDerivAt ⟨WX,X.2.le⟩ Y H DX
      rw [slope_def_field,GX,sub_zero] at Q
      exact by simpa using (le_div_iff₀ (sub_pos.mpr H)).mp Q
    · simpa [←H,GX]
    · have Q := CONV.slope_le_of_hasDerivAt Y ⟨WX,X.2.le⟩ H DX
      rw [slope_def_field,GX,zero_sub] at Q
      exact neg_nonpos.mp (by simpa using (div_le_iff₀ (sub_pos.mpr H)).mp Q)
  apply sub_nonneg.mp
  change 0≤gap x v
  by_cases WV : w≤v
  · exact Above v ⟨WV,V.2⟩
  · have B : v/w ≤ 1 := (div_le_one W0).mpr (le_of_not_ge WV)
    have B0 : 0≤v/w := div_nonneg V.1 W0.le
    have E := CONC.2 (show (0:ℝ)∈Icc 0 w from ⟨le_rfl,W0.le⟩)
      (show w∈Icc 0 w from ⟨W0.le,le_rfl⟩) (sub_nonneg.mpr B) B0
      (show (1-v/w)+v/w=1 by ring)
    simp only [smul_eq_mul,gap_zero X,mul_zero,zero_add,div_mul_cancel₀ _ W0.ne'] at E
    exact (mul_nonneg B0 (Above w ⟨le_rfl,WX.trans X.2.le⟩)).trans E

end FranklV22YZB18SharpDisplacement
#print axioms FranklV22YZB18SharpDisplacement.actual_S36_sharp_tangent
