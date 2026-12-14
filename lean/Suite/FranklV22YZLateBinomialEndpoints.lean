import Suite.FranklV22YZLatePhysicalBinomialReserve
import Suite.FranklV22YZEarlyCountCurvature

namespace FranklV22YZLateBinomialEndpoints
open Real Set
open FranklV22YZEarlyCountCurvature (KL)
open FranklV22YZLatePhysicalBinomialReserve (xi)

noncomputable def bg (m : ℝ) := 1-m*m
noncomputable def τ (m : ℝ) := 2*m/(1+m)
noncomputable def w (a m : ℝ) := bg m*(1-a*τ m)
noncomputable def c0 (a m : ℝ) := (log (w a m)-xi a m*log (bg m))/log (1-τ m)

theorem τ_range {m : ℝ} (hm : m∈Ioo (0:ℝ) 1) : τ m∈Ioo (0:ℝ) 1 := by
  have H : 0<1+m := by linarith [hm.1]
  unfold τ
  exact ⟨div_pos (mul_pos (by norm_num) hm.1) H,
    (div_lt_iff₀ H).2 (by linarith [hm.2])⟩

theorem bg_range {m : ℝ} (hm : m∈Ioo (0:ℝ) 1) : bg m∈Ioo (0:ℝ) 1 := by
  have M : 0<m*m := mul_pos hm.1 hm.1
  have K : m*m<1 := (mul_lt_of_lt_one_right hm.1 hm.2).trans hm.2
  exact ⟨sub_pos.mpr K,by unfold bg; linarith⟩

theorem w_range {m a : ℝ} (hm : m∈Ioo (0:ℝ) 1) (ha : a∈Ioo (0:ℝ) (1/2)) :
    0<w a m ∧ w a m<bg m := by
  have T := τ_range hm
  have B := bg_range hm
  have p : 0<a*τ m := mul_pos ha.1 T.1
  have H : a*τ m<1 := (mul_lt_of_lt_one_right ha.1 T.2).trans (ha.2.trans (by norm_num))
  exact ⟨mul_pos B.1 (sub_pos.mpr H),mul_lt_of_lt_one_right B.1 (by linarith)⟩

theorem w_omission_identity {m a : ℝ} (hm : 0<m) :
    1-w a m=m*m+2*a*m*(1-m) := by
  unfold w bg τ
  field_simp [show 1+m≠0 by linarith]
  ring

theorem strict_log_chord {m a : ℝ} (hm : m∈Ioo (0:ℝ) 1) (ha : a∈Ioo (0:ℝ) (1/2)) :
    (1-2*a)*log m<log (2*a+(1-2*a)*m) := by
  let f := fun x : ℝ => log (2*a+(1-2*a)*x)-(1-2*a)*log x
  have a0 : 0<1-2*a := by linarith [ha.2]
  have hd (x : ℝ) (hx : x∈Icc m 1) :
      HasDerivAt f (-2*a*(1-2*a)*(1-x)/(x*(2*a+(1-2*a)*x))) x := by
    have xp := hm.1.trans_le hx.1
    have up : 0<2*a+(1-2*a)*x := add_pos (mul_pos (by norm_num) ha.1) (mul_pos a0 xp)
    have h1 := ((hasDerivAt_const x (2*a)).add ((hasDerivAt_id x).const_mul (1-2*a))).log up.ne'
    have h2 := (hasDerivAt_log xp.ne').const_mul (1-2*a)
    have DD := h1.sub h2
    convert DD using 1
    simp only [id_eq,zero_add,mul_one]
    field_simp [xp.ne',up.ne']
    ring
  have anti : StrictAntiOn f (Icc m 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact fun x hx=>(hd x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd x ⟨hx.1.le,hx.2.le⟩).deriv]
      exact div_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith [ha.1]) a0) (sub_pos.mpr hx.2))
        (mul_pos (hm.1.trans hx.1) (add_pos (mul_pos (by norm_num) ha.1) (mul_pos a0 (hm.1.trans hx.1))))
  have F1 : f 1=0 := by
    dsimp [f]
    rw [show 2*a+(1-2*a)*1=1 by ring,log_one]
    ring
  have Z := anti ⟨le_rfl,hm.2.le⟩ ⟨hm.2.le,le_rfl⟩ hm.2
  rw [F1] at Z
  exact sub_pos.mp Z

theorem binomial_xi_strict_upper {m a : ℝ} (hm : m∈Ioo (0:ℝ) 1)
    (ha : a∈Ioo (0:ℝ) (1/2)) : xi a m<1-a := by
  have d : 0<1-2*a := by linarith [ha.2]
  have E : m*m+2*a*m*(1-m)=m*(2*a+(1-2*a)*m) := by ring
  have U : 0<2*a+(1-2*a)*m := add_pos (mul_pos (by norm_num) ha.1) (mul_pos d hm.1)
  have logneg : log (m*m)<0 := by
    rw [log_mul hm.1.ne' hm.1.ne']
    linarith [log_neg hm.1 hm.2]
  unfold xi
  rw [E]
  apply (div_lt_iff_of_neg logneg).2
  rw [log_mul hm.1.ne' U.ne',log_mul hm.1.ne' hm.1.ne']
  linear_combination strict_log_chord hm ha

theorem c0_positive {m a : ℝ} (hm : m∈Ioo (0:ℝ) 1) (ha : a∈Ioo (0:ℝ) (1/2)) :
    0<c0 a m := by
  obtain ⟨W,Wb⟩ := w_range hm ha
  have B := bg_range hm
  have T := τ_range hm
  have Xi : xi a m<1 := (binomial_xi_strict_upper hm ha).trans (by linarith [ha.1])
  have N : log (bg m)<0 := log_neg B.1 B.2
  have S : log (w a m)<log (bg m) := log_lt_log W Wb
  have NT : log (bg m)<xi a m*log (bg m) := by
    simpa only [one_mul] using mul_lt_mul_of_neg_right Xi N
  exact div_pos_of_neg_of_neg (sub_neg.mpr (S.trans NT))
    (log_neg (sub_pos.mpr T.2) (by linarith [T.1]))

theorem first_endpoint_forces_xi {m a : ℝ} (hm : m∈Ioo (0:ℝ) 1) :
    KL 0 (w a m)=xi a m*KL 0 (bg m) := by
  unfold KL
  simp only [log_one,log_zero,sub_zero,zero_mul,zero_add,one_mul,zero_sub]
  rw [w_omission_identity hm.1,show 1-bg m=m*m by unfold bg; ring]
  unfold xi
  have H : log (m*m)≠0 := by
    have h := log_neg hm.1 hm.2
    rw [log_mul hm.1.ne' hm.1.ne']
    linarith
  field_simp [H]

theorem second_endpoint_forces_c0 {m a : ℝ} (hm : m∈Ioo (0:ℝ) 1) :
    KL 1 (w a m)=xi a m*KL 1 (bg m)+c0 a m*KL 0 (τ m) := by
  unfold KL c0
  simp only [sub_self,sub_zero,log_one,log_zero,zero_mul,one_mul,add_zero,zero_add,zero_sub]
  have T := τ_range hm
  have P : log (1-τ m)≠0 := (log_neg (sub_pos.mpr T.2) (by linarith [T.1])).ne
  field_simp [P]
  ring

end FranklV22YZLateBinomialEndpoints
#print axioms FranklV22YZLateBinomialEndpoints.second_endpoint_forces_c0
