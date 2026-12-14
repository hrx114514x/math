import Suite.FranklV22YZLateBinomialEndpoints
import Suite.FranklV22YZLateBinomialInitialSlope

namespace FranklV22YZLateBinomialC0
open Real Set
open FranklV22YZLateBinomialEndpoints
open FranklV22YZLatePhysicalBinomialReserve (xi)
open FranklV22YZLateBinomialInitialSlope

private noncomputable def G (m : ℝ) := bg m*τ m
noncomputable def J (m a : ℝ) :=
  log (w a m)-log (1-w a m)*log (bg m)/log (m*m)-a*log (1-τ m)
noncomputable def Jd (m a : ℝ) :=
  -G m/w a m-G m*log (bg m)/((1-w a m)*log (m*m))-log (1-τ m)
noncomputable def Jdd (m a : ℝ) :=
  (G m)^2*(-1/(w a m)^2+log (bg m)/(log (m*m)*(1-w a m)^2))

private theorem w_closed {m a : ℝ} (M : m∈Ioo (0:ℝ) 1) (A : a∈Icc (0:ℝ) (1/2)) :
    w a m∈Ioo (0:ℝ) 1 := by
  have B := bg_range M
  have T := τ_range M
  have P : a*τ m≤1/2 := (mul_le_of_le_one_right A.1 T.2.le).trans A.2
  have S : 0≤a*τ m := mul_nonneg A.1 T.1.le
  exact ⟨mul_pos B.1 (by linarith),((mul_le_of_le_one_right B.1.le (by linarith)).trans_lt B.2)⟩

private theorem log_square_neg {m : ℝ} (M : m∈Ioo (0:ℝ) 1) : log (m*m)<0 := by
  rw [log_mul M.1.ne' M.1.ne']
  linarith [log_neg M.1 M.2]

private theorem w_deriv (m a : ℝ) : HasDerivAt (fun x=>w x m) (-G m) a := by
  have F := (hasDerivAt_const a 1).sub ((hasDerivAt_id a).mul (hasDerivAt_const a (τ m)))
  have H := F.const_mul (bg m)
  convert H using 1
  simp only [G,id_eq,one_mul,mul_zero,add_zero,zero_sub]
  ring

private theorem J_deriv {m a : ℝ} (M : m∈Ioo (0:ℝ) 1) (A : a∈Icc (0:ℝ) (1/2)) :
    HasDerivAt (J m) (Jd m a) a := by
  have W := w_closed M A
  have F := w_deriv m a
  have L := F.log W.1.ne'
  have B := ((hasDerivAt_const a 1).sub F).log (sub_pos.mpr W.2).ne'
  have BD := (B.mul (hasDerivAt_const a (log (bg m)))).div_const (log (m*m))
  have C := (hasDerivAt_id a).mul (hasDerivAt_const a (log (1-τ m)))
  convert (L.sub BD).sub C using 1
  unfold Jd
  simp only [zero_sub,neg_neg,mul_zero,add_zero,one_mul]
  field_simp [W.1.ne',(sub_pos.mpr W.2).ne',(log_square_neg M).ne] <;> ring

private theorem Jd_deriv {m a : ℝ} (M : m∈Ioo (0:ℝ) 1) (A : a∈Icc (0:ℝ) (1/2)) :
    HasDerivAt (Jd m) (Jdd m a) a := by
  have W := w_closed M A
  have F := w_deriv m a
  have G0 := log_square_neg M
  have F1 := (hasDerivAt_const a (-G m)).div F W.1.ne'
  have F2 := ((hasDerivAt_const a 1).sub F).mul (hasDerivAt_const a (log (m*m)))
  have D := (hasDerivAt_const a (G m*log (bg m))).div F2 (mul_ne_zero (sub_pos.mpr W.2).ne' G0.ne)
  convert ((F1.sub D).sub (hasDerivAt_const a (log (1-τ m)))) using 1
  unfold Jdd
  simp only [zero_sub,neg_neg,zero_mul,mul_zero,add_zero,sub_zero]
  field_simp [W.1.ne',(sub_pos.mpr W.2).ne',G0.ne]
  ring

private theorem antitone_Jdd {m : ℝ} (M : m∈Ioo (0:ℝ) 1) :
    AntitoneOn (Jdd m) (Icc (0:ℝ) (1/2)) := by
  have GP : 0<G m := mul_pos (bg_range M).1 (τ_range M).1
  intro a A b B ab
  have wa := w_closed M A
  have wb := w_closed M B
  have H : w b m≤w a m := by
    unfold w
    apply mul_le_mul_of_nonneg_left _ (bg_range M).1.le
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right ab (τ_range M).1.le) _
  have Q : log (bg m)/log (m*m)≥0 :=
    (div_pos_of_neg_of_neg (log_neg (bg_range M).1 (bg_range M).2) (log_square_neg M)).le
  have T1 : -1/(w b m)^2≤-1/(w a m)^2 := by
    simp only [neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos wb.1)
      (pow_le_pow_left₀ wb.1.le H 2))
  have T2 : (log (bg m)/log (m*m))/(1-w b m)^2≤(log (bg m)/log (m*m))/(1-w a m)^2 :=
    div_le_div_of_nonneg_left Q (sq_pos_of_pos (sub_pos.mpr wa.2))
      (pow_le_pow_left₀ (sub_nonneg.mpr wa.2.le) (sub_le_sub_left H 1) 2)
  unfold Jdd
  rw [←div_div,←div_div]
  exact mul_le_mul_of_nonneg_left (add_le_add T1 T2) (sq_nonneg _)

private theorem τ_complement {m : ℝ} (M : 0<m) : 1-τ m=(1-m)/(1+m) := by
  unfold τ
  field_simp [show 1+m≠0 by linarith]
  ring

private theorem bg_factor (m : ℝ) : bg m=(1-m)*(1+m) := by unfold bg; ring

private theorem J_zero {m : ℝ} (M : m∈Ioo (0:ℝ) 1) : J m 0=0 := by
  have H : 1-bg m=m*m := by unfold bg; ring
  have E : w 0 m=bg m := by simp [w]
  unfold J
  rw [E,H]
  field_simp [(log_square_neg M).ne] <;> ring

private theorem J_half {m : ℝ} (M : m∈Ioo (0:ℝ) 1) : J m (1/2)=0 := by
  have P : 0<1+m := by linarith [M.1]
  have W : w (1/2) m=1-m := by
    unfold w bg τ
    field_simp [P.ne']
    ring
  have S : 1-(1-m)=m := by ring
  unfold J
  rw [W,S,bg_factor,τ_complement M.1,log_mul M.1.ne' M.1.ne',
    log_mul (sub_pos.mpr M.2).ne' P.ne',log_div (sub_pos.mpr M.2).ne' P.ne']
  have H : log m≠0 := (log_neg M.1 M.2).ne
  field_simp [H]
  ring

theorem initial_actual_Jd_strict {m : ℝ} (M0 : 0.60≤m) (M1 : m<1) : 0<Jd m 0 := by
  have M : m∈Ioo (0:ℝ) 1 := ⟨by linarith,M1⟩
  have T := τ_range M
  have B := bg_range M
  have lq := log_square_neg M
  have Y : m*m∈Ioo (0:ℝ) 1 := ⟨mul_pos M.1 M.1,(mul_lt_of_lt_one_right M.1 M.2).trans M.2⟩
  have F := log_mean_bound Y
  change bg m/(-log (m*m))≤(1+m*m)/2 at F
  have gneg := log_neg B.1 B.2
  have U := mul_le_mul_of_nonpos_right F gneg.le
  have J1 := actual_initial_slope_aux_positive M0 M1
  have posScale : 0<2*(m*m)/τ m := div_pos (mul_pos (by norm_num) Y.1) T.1
  have p : 0<1+m := by linarith [M.1]
  have scale : 2*(m*m)/τ m=m*(1+m) := by
    unfold τ
    field_simp [M.1.ne',p.ne']
    ring
  have ref : j1 m = -2*(m*m)+(1+m*m)*log (bg m)-2*(m*m)/τ m*log (1-τ m) := by
    unfold j1
    rw [scale,bg_factor,τ_complement M.1,log_mul (sub_pos.mpr M.2).ne' p.ne',
      log_div (sub_pos.mpr M.2).ne' p.ne']
    ring
  have d0 : 2*(m*m)/τ m*Jd m 0=
      -2*(m*m)+2*(bg m/(-log (m*m)))*log (bg m)-2*(m*m)/τ m*log (1-τ m) := by
    unfold Jd G
    rw [show w 0 m=bg m by simp [w],show 1-bg m=m*m by unfold bg; ring]
    field_simp [T.1.ne',B.1.ne',Y.1.ne',lq.ne,M.1.ne']
    ring
  have H : j1 m≤2*(m*m)/τ m*Jd m 0 := by
    rw [ref,d0]
    linarith only [U]
  exact (mul_pos_iff_of_pos_left posScale).1 (J1.trans_le H)

private theorem slope {f d : ℝ→ℝ} {a b : ℝ} (ab : a<b)
    (H : ∀ u∈Icc a b,HasDerivAt f (d u) u) :
    ∃ u∈Ioo a b, d u=(f b-f a)/(b-a) := by
  obtain ⟨u,hu,E⟩ := exists_deriv_eq_slope f ab
    (fun u hu=>(H u hu).continuousAt.continuousWithinAt)
    (fun u hu=>(H u ⟨hu.1.le,hu.2.le⟩).differentiableAt.differentiableWithinAt)
  rw [(H u ⟨hu.1.le,hu.2.le⟩).deriv] at E
  exact ⟨u,hu,E⟩

theorem J_positive {m a : ℝ} (M0 : 0.60≤m) (M1 : m<1)
    (A : a∈Ioo (0:ℝ) (1/2)) : 0<J m a := by
  have M : m∈Ioo (0:ℝ) 1 := ⟨by linarith,M1⟩
  have H0 := initial_actual_Jd_strict M0 M1
  have H1 := antitone_Jdd M
  by_contra! bad
  obtain ⟨d,hd,Ed⟩ := slope A.1 (fun z hz=>J_deriv M ⟨hz.1,hz.2.trans A.2.le⟩)
  have D : Jd m d≤0 := by
    rw [Ed,J_zero M,sub_zero,sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg bad A.1.le
  obtain ⟨e,he,Ee⟩ := slope hd.1 (fun z hz=>Jd_deriv M ⟨hz.1,hz.2.trans (hd.2.trans A.2).le⟩)
  have F : Jdd m e<0 := by
    rw [Ee,sub_zero]
    exact div_neg_of_neg_of_pos (by linarith) hd.1
  have H (x : ℝ) (hx : x∈Ioo a (1/2)) : Jd m x<0 := by
    obtain ⟨u,hu,Eu⟩ := slope (hd.2.trans hx.1) (fun z hz=>
      Jd_deriv M ⟨hd.1.le.trans hz.1,hz.2.trans hx.2.le⟩)
    have n : Jdd m u<0 :=
      (H1 ⟨he.1.le,(he.2.trans (hd.2.trans A.2)).le⟩
        ⟨(hd.1.trans hu.1).le,(hu.2.trans hx.2).le⟩ (he.2.trans hu.1).le).trans_lt F
    rw [Eu] at n
    have V := (div_lt_iff₀ (sub_pos.mpr (hd.2.trans hx.1))).1 n
    linarith
  obtain ⟨u,hu,Eu⟩ := slope A.2 (fun z hz=>J_deriv M ⟨A.1.le.trans hz.1,hz.2⟩)
  have n := H u hu
  rw [Eu,J_half M,zero_sub] at n
  exact (not_lt_of_ge (div_nonneg (neg_nonneg.mpr bad) (sub_nonneg.mpr A.2.le))) n

theorem actual_c0_strict_lt_arm {m a : ℝ} (M0 : 0.60≤m) (M1 : m<1)
    (A : a∈Ioo (0:ℝ) (1/2)) : c0 a m<a := by
  have M : m∈Ioo (0:ℝ) 1 := ⟨by linarith,M1⟩
  have T := τ_range M
  have N := log_neg (sub_pos.mpr T.2) (by linarith [T.1] : 1-τ m<1)
  have P := J_positive M0 M1 A
  unfold J at P
  rw [w_omission_identity M.1] at P
  unfold c0 xi
  apply (div_lt_iff_of_neg N).2
  rw [div_mul_eq_mul_div]
  linarith

end FranklV22YZLateBinomialC0
#print axioms FranklV22YZLateBinomialC0.actual_c0_strict_lt_arm
