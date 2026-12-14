import Suite.FranklV22YZLateGibbsAlgebra
import Suite.FranklV22YZLateSingleCrossing
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace FranklV22YZLateActualGibbs.Kernel
open Real Set Filter
open scoped Topology
open FranklV22YZLateSingleCrossing (actual_gibbs_envelope_from_strict_crossing)

theorem L_strict_concave (K : Kernel) : StrictConcaveOn ℝ (Ioi 0) K.L := by
  have C := FranklV22YZLateStieltjesFree.true_S28_curve_strictly_concave K.b_range
  refine ⟨convex_Ioi 0,?_⟩
  intro x hx y hy hne a b ha hb hab
  have X' : 1+x∈Ioi (1:ℝ) := by
    change (1:ℝ)<1+x
    simpa only [add_zero] using add_lt_add_left (show 0<x from hx) (1:ℝ)
  have Y' : 1+y∈Ioi (1:ℝ) := by
    change (1:ℝ)<1+y
    simpa only [add_zero] using add_lt_add_left (show 0<y from hy) (1:ℝ)
  have T := C.2 X' Y'
    (show 1+x≠1+y by intro H; exact hne (by linarith)) ha hb hab
  simp only [smul_eq_mul] at T ⊢
  have A : a*(1+x)+b*(1+y)=1+(a*x+b*y) := by linarith
  rw [A] at T
  exact T

theorem P_strict_concave (K : Kernel) : StrictConcaveOn ℝ (Ioi 0) K.P := by
  refine ⟨convex_Ioi 0,?_⟩
  intro x hx y hy hne a b ha hb hab
  have T := K.L_strict_concave.2 hx hy hne ha hb hab
  have W := (convexOn_rpow K.order_gt_one.le).2 (show x∈Ici (0:ℝ) from (show 0<x from hx).le)
    (show y∈Ici (0:ℝ) from (show 0<y from hy).le) ha.le hb.le hab
  simp only [smul_eq_mul] at T W ⊢
  have vpos : 0<a*x+b*y := add_pos (mul_pos ha hx) (mul_pos hb hy)
  rw [rpow_def_of_pos hx,rpow_def_of_pos hy,rpow_def_of_pos vpos] at W
  rw [mul_comm (log x),mul_comm (log y),mul_comm (log (a*x+b*y))] at W
  have H := mul_le_mul_of_nonneg_left W K.coeff_pos.le
  unfold P
  have G : a*((1-K.a)/K.a)+b*((1-K.a)/K.a)=(1-K.a)/K.a := by
    rw [←add_mul,hab,one_mul]
  linarith only [T,H,G]

private theorem exp_decay {c : ℝ} (h : 0<c) : Tendsto (fun t : ℝ=> exp (-c*t)) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos h)).mpr tendsto_id)

private noncomputable def renormalized (K : Kernel) (t : ℝ) :=
  exp (K.η*log (exp (-t)+K.u₀))-exp (-K.η*t)

private theorem renormalized_eq (K : Kernel) (t : ℝ) :
    K.renormalized t=(K.Pow t-1)*exp (-K.η*t) := by
  have P : 0<exp (-t)+K.u₀ := add_pos (exp_pos _) K.u₀_pos
  have U : 1+K.U t=exp t*(exp (-t)+K.u₀) := by
    unfold U
    rw [mul_add,←exp_add,add_neg_cancel,exp_zero,mul_comm (exp t) K.u₀]
  have E : K.Pow t*exp (-K.η*t) = exp (K.η*log (exp (-t)+K.u₀)) := by
    unfold Pow
    rw [U,log_mul (exp_pos t).ne' P.ne',log_exp,←exp_add]
    congr 1
    ring
  unfold renormalized
  rw [←E]
  ring

private theorem F_renorm (K : Kernel) (t : ℝ) :
    K.F t=log (((1-K.g)/K.g)*K.renormalized t)-K.η*K.c*log (K.Sumτ t) := by
  have c : 0<(1-K.g)/K.g := div_pos (sub_pos.mpr K.hg.2) K.hg.1
  have W : 0<K.Pow t-1 := sub_pos.mpr (K.Pow_lt t)
  rw [renormalized_eq,←mul_assoc,log_mul (mul_pos c W).ne' (exp_pos _).ne',log_exp]
  unfold F
  ring

theorem F_tendsto_zero (K : Kernel) : Tendsto K.F atTop (𝓝 0) := by
  have n1 : Tendsto (fun t : ℝ=>exp (-t)) atTop (𝓝 0) := by
    simpa only [neg_one_mul] using (exp_decay (by norm_num : (1:ℝ)>0))
  have U0 : Tendsto (fun t : ℝ=>exp (-t)+K.u₀) atTop (𝓝 K.u₀) := by
    simpa using n1.add_const K.u₀
  have LG := (continuousAt_log K.u₀_pos.ne').tendsto.comp U0
  have PL := continuous_exp.continuousAt.tendsto.comp (LG.const_mul K.η)
  have H : Tendsto K.renormalized atTop (𝓝 (exp (K.η*log K.u₀))) := by
    have Xh : Tendsto (fun t:ℝ=>exp (-K.η*t)) atTop (𝓝 0) := exp_decay K.η_pos
    unfold renormalized
    simpa only [sub_zero] using PL.sub Xh
  have M := H.const_mul ((1-K.g)/K.g)
  have mp : 0<(1-K.g)/K.g*exp (K.η*log K.u₀) :=
    mul_pos (div_pos (sub_pos.mpr K.hg.2) K.hg.1) (exp_pos _)
  have L1 := (continuousAt_log mp.ne').tendsto.comp M
  have X : Tendsto K.expτ atTop (𝓝 0) := by
    convert exp_decay (div_pos K.ha.1 K.hc.1) using 1
    ext t
    unfold expτ
    congr 1
    ring
  have Q : Tendsto K.Sumτ atTop (𝓝 (1-K.τ)) := by
    simpa [Sumτ] using (X.const_mul K.τ).const_add (1-K.τ)
  have L2 := ((continuousAt_log (sub_pos.mpr K.ht.2).ne').tendsto.comp Q).const_mul (K.η*K.c)
  have T := L1.sub L2
  have V : log ((1-K.g)/K.g*exp (K.η*log K.u₀))-K.η*K.c*log (1-K.τ)=0 := by
    have g0 := (sub_pos.mpr K.hg.2).ne'
    have w0 := (sub_pos.mpr K.hw.2).ne'
    unfold u₀
    rw [log_mul (div_pos (sub_pos.mpr K.hg.2) K.hg.1).ne' (exp_pos _).ne',
      log_div g0 K.hg.1.ne',log_exp,log_div K.hw.1.ne' w0]
    have W := K.log_normalization
    rw [K.hC]
    have E : K.η*K.ξ=1 := by unfold η; field_simp [show K.ξ≠0 by linarith [K.hx.1]]
    linear_combination -W + (log K.g)*E
  rw [V] at T
  convert T using 1
  exact funext K.F_renorm

theorem Gibbs_F_nonnegative (K : Kernel) (t : ℝ) : 0≤K.F t := by
  have U : StrictMono K.U := fun x y H=>mul_lt_mul_of_pos_left (exp_lt_exp.mpr H) K.u₀_pos
  exact actual_gibbs_envelope_from_strict_crossing K.F K.rawD K.P K.U K.scale K.P_strict_concave U
    K.U_pos K.actual_F_deriv K.scale_pos K.rawD_eq_crossing K.F_zero K.P_zero_at_turn K.F_tendsto_zero t

end FranklV22YZLateActualGibbs.Kernel
#print axioms FranklV22YZLateActualGibbs.Kernel.Gibbs_F_nonnegative
