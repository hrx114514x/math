import Suite.FranklV22YZLateActualGibbs

namespace FranklV22YZLateActualGibbs.Kernel
open Real Set

noncomputable def order (K : Kernel) := K.a/K.c
noncomputable def cf (K : Kernel) := (1-K.τ)/(K.a*K.τ)
noncomputable def coeff (K : Kernel) := K.cf*exp (-(K.order)*log K.u₀)
noncomputable def P (K : Kernel) (u : ℝ) :=
  K.L u-(1-K.a)/K.a-K.coeff*exp (K.order*log u)
noncomputable def scale (K : Kernel) (t : ℝ) :=
  K.η*(K.a*K.τt t)/(1+K.L (K.U t))

theorem order_gt_one (K : Kernel) : 1<K.order :=
  (lt_div_iff₀ K.hc.1).2 (by simpa using K.hc.2)
theorem cf_pos (K : Kernel) : 0<K.cf := div_pos (sub_pos.mpr K.ht.2) (mul_pos K.ha.1 K.ht.1)
theorem coeff_pos (K : Kernel) : 0<K.coeff := mul_pos K.cf_pos (exp_pos _)

theorem log_normalization (K : Kernel) :
    K.η*log (1-K.w)=log (1-K.g) := by
  rw [K.hX]
  unfold η
  field_simp [show K.ξ≠0 by linarith [K.hx.1]]

theorem L_form (K : Kernel) (u : ℝ) :
    K.L u=u/(1-exp (-K.b*log (1+u))) := by
  unfold L FranklV22YZLateStieltjesFree.curve FranklV22YZLateStieltjesFree.den
    FranklV22YZLateStieltjesFree.mPow
  have H : 1+u-1=u := by ring
  rw [H]

theorem L_pos (K : Kernel) {u : ℝ} (U : 0<u) : 0<K.L u := by
  rw [L_form]
  apply div_pos U
  apply sub_pos.mpr
  calc
    _ < exp 0 := exp_lt_exp.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos K.b_range.1)
      (log_pos (by linarith)))
    _ = _ := exp_zero

private theorem u0_add_one (K : Kernel) : 1+K.u₀=(1-K.w)⁻¹ := by
  unfold u₀
  field_simp [(sub_pos.mpr K.hw.2).ne']

theorem Pow_zero (K : Kernel) : K.Pow 0=(1-K.g)⁻¹ := by
  have U : K.U 0=K.u₀ := by simp [U,exp_zero]
  unfold Pow
  rw [U,K.u0_add_one,log_inv,mul_neg,K.log_normalization,exp_neg,exp_log (sub_pos.mpr K.hg.2)]

private theorem τt_zero (K : Kernel) : K.τt 0=K.τ := by
  have E : K.expτ 0=1 := by simp [expτ]
  have T : K.Sumτ 0=1 := by simp [Sumτ,E]
  simp [τt,E,T]

theorem F_zero (K : Kernel) : K.F 0=0 := by
  have E : K.expτ 0=1 := by simp [expτ]
  have T : K.Sumτ 0=1 := by simp [Sumτ,E]
  have G : ((1-K.g)/K.g)*(K.Pow 0-1)=1 := by
    rw [K.Pow_zero]
    field_simp [K.hg.1.ne',(sub_pos.mpr K.hg.2).ne'] <;> ring
  unfold F
  simp [G,T,log_one]

private theorem cancel_ratio {u W : ℝ} (U : 0<u) (W1 : 1<W) :
    u*((1+u)*W)/((1+u)*((1+u)*W-1))-1 = -1/(1+u/(1-W⁻¹)) := by
  have P : 0<W := by linarith
  have V : 1<(1+u)*W := by
    have I : W<(1+u)*W := by nlinarith [mul_pos U P]
    exact W1.trans I
  have Wp : 0<1-W⁻¹ := by
    rw [← one_div]
    exact sub_pos.mpr ((div_lt_iff₀ P).2 (by linarith))
  have D : 0<1+u/(1-W⁻¹) := add_pos_of_pos_of_nonneg (by norm_num) (div_nonneg U.le Wp.le)
  have E : 1-W⁻¹=(W-1)/W := by field_simp [P.ne']
  have Q : 1+u/(1-W⁻¹)=((1+u)*W-1)/(W-1) := by
    rw [E]
    field_simp [P.ne',(sub_pos.mpr W1).ne'] <;> ring
  rw [Q]
  field_simp [(sub_pos.mpr V).ne',(sub_pos.mpr W1).ne',
    (show 1+u≠0 by linarith)] <;> ring

theorem fraction_formula (K : Kernel) (t : ℝ) :
    K.U t*K.Pow t/((1+K.U t)*(K.Pow t-1))-1 = -1/(1+K.L (K.U t)) := by
  have A : 1<1+K.U t := by linarith [K.U_pos t]
  let W := exp (K.b*log (1+K.U t))
  have WW : 1<W := by
    calc
      (1:ℝ)=exp 0 := exp_zero.symm
      _<W := exp_lt_exp.mpr (mul_pos K.b_range.1 (log_pos A))
  have PW : K.Pow t=(1+K.U t)*W := by
    have E : K.η*log (1+K.U t)=log (1+K.U t)+K.b*log (1+K.U t) := by unfold b; ring
    unfold Pow W
    rw [E,exp_add,exp_log (by linarith)]
  have EN : exp (-K.b*log (1+K.U t))=W⁻¹ := by
    unfold W
    rw [←exp_neg]
    congr 1
    ring
  rw [PW,L_form,EN]
  exact cancel_ratio (K.U_pos t) WW

theorem P_at_U (K : Kernel) (t : ℝ) :
    K.P (K.U t)=K.L (K.U t)-(1-K.a)/K.a-K.cf*exp (K.a*t/K.c) := by
  unfold P coeff
  have S : log (K.U t)=log K.u₀+t := by
    unfold U
    rw [log_mul K.u₀_pos.ne' (exp_pos t).ne',log_exp]
  rw [S,mul_assoc,←exp_add]
  congr 2
  unfold order
  ring

theorem inv_tau_ratio (K : Kernel) (t : ℝ) :
    1/(K.a*K.τt t)=1/K.a+K.cf*exp (K.a*t/K.c) := by
  have E : exp (K.a*t/K.c)=(K.expτ t)⁻¹ := by
    unfold expτ
    rw [←exp_neg]
    congr 1
    ring
  rw [E]
  have G : K.expτ t≠0 := (exp_pos _).ne'
  unfold τt Sumτ cf
  field_simp [K.ha.1.ne',K.ht.1.ne',G,(K.Sumτ_pos t).ne'] <;> ring

theorem scale_pos (K : Kernel) (t : ℝ) : 0<K.scale t := by
  unfold scale
  exact div_pos (mul_pos K.η_pos (mul_pos K.ha.1 (K.τt_pos t)))
    (by linarith [K.L_pos (K.U_pos t)])

theorem rawD_eq_crossing (K : Kernel) (t : ℝ) :
    K.rawD t=K.scale t*K.P (K.U t) := by
  have E : K.L (K.U t)-(1-K.a)/K.a-K.cf*exp (K.a*t/K.c) =
      1+K.L (K.U t)-1/(K.a*K.τt t) := by
    rw [inv_tau_ratio]
    field_simp [K.ha.1.ne']
    ring
  unfold rawD scale
  rw [fraction_formula,P_at_U,E]
  field_simp [(show 1+K.L (K.U t)≠0 by linarith [K.L_pos (K.U_pos t)]),
    K.ha.1.ne',(K.τt_pos t).ne']
  ring

theorem P_zero_at_turn (K : Kernel) : K.P (K.U 0)=0 := by
  have U : K.U 0=K.u₀ := by simp [U,exp_zero]
  have E : K.u₀*(1-K.g)⁻¹/((1+K.u₀)*((1-K.g)⁻¹-1))=K.w/K.g := by
    unfold u₀
    field_simp [K.hw.1.ne',K.hg.1.ne',(sub_pos.mpr K.hw.2).ne',(sub_pos.mpr K.hg.2).ne'] <;> ring
  have Z : K.rawD 0=0 := by
    unfold rawD
    rw [U,K.Pow_zero,K.τt_zero,E,K.hW]
    field_simp [K.hg.1.ne'] <;> ring
  rw [rawD_eq_crossing] at Z
  exact (mul_eq_zero.mp Z).resolve_left (K.scale_pos 0).ne'

end FranklV22YZLateActualGibbs.Kernel
#print axioms FranklV22YZLateActualGibbs.Kernel.P_zero_at_turn
