import Suite.FranklV22YZB18SharpDisplacement
import Suite.FranklV22ShiftRatEntropy
import Suite.FranklV22YZLateS30RawAccount

namespace FranklV22YZB18SlopePrice
open Real Set
open FranklV22ShiftRatLog (lower upper normalized directed_log)
open FranklV22ShiftRatEntropy (Hhi bounded_h)
open FranklV22YZEarlyRawTransfer (sourceA sourceT sourceν bitEntropy_eq_bin)
open FranklV22YZLateS30RawAccount (originalB sourceA_above_weighted_trigger)

noncomputable def f (u : ℝ) := (1-(3/4)*u)*(-log (1-u))-log (1+u)
noncomputable def fp (u : ℝ) := (3/4)*log (1-u)+(3/4)+1/(4*(1-u))-1/(1+u)

theorem fd {u : ℝ} (U : u∈Ioo (0:ℝ) 1) : HasDerivAt f (fp u) u := by
  have D := sub_pos.mpr U.2
  have E : 0<1+u := by linarith [U.1]
  have A := ((hasDerivAt_id u).const_mul (3/4:ℝ)).const_sub (1:ℝ)
  have B := (((hasDerivAt_id u).const_sub (1:ℝ)).log D.ne').neg
  have C := (((hasDerivAt_id u).const_add (1:ℝ)).log E.ne')
  convert (A.mul B).sub C using 1
  simp only [fp,id_eq]
  field_simp [D.ne',E.ne']
  ring

theorem fpd {u : ℝ} (U : u∈Ioo (0:ℝ) 1) :
    HasDerivAt fp ((3*u^3+8*u^2-9*u+2)/(4*(1-u)^2*(1+u)^2)) u := by
  have D := sub_pos.mpr U.2
  have E : 0<1+u := by linarith [U.1]
  have A := ((((hasDerivAt_id u).const_sub (1:ℝ)).log D.ne').const_mul (3/4:ℝ)).add_const (3/4:ℝ)
  have B := (hasDerivAt_const u (1:ℝ)).div
    (((hasDerivAt_id u).const_sub (1:ℝ)).const_mul (4:ℝ)) (mul_ne_zero (by norm_num) D.ne')
  have C := (hasDerivAt_const u (1:ℝ)).div
    ((hasDerivAt_id u).const_add (1:ℝ)) E.ne'
  convert (A.add B).sub C using 1
  simp only [id_eq]
  field_simp [D.ne',E.ne']
  ring

theorem numeric_logs :
    (-0.917:ℝ)<log (0.4:ℝ) ∧ log (0.45:ℝ)< -0.798 ∧
    log (1.55:ℝ)<0.439 ∧ log (2:ℝ)<0.694 := by
  have A := directed_log (0.4:ℚ) (by norm_num) (by native_decide)
  have B := directed_log (0.45:ℚ) (by norm_num) (by native_decide)
  have C := directed_log (1.55:ℚ) (by norm_num) (by native_decide)
  have D := directed_log (2:ℚ) (by norm_num) (by native_decide)
  have P : (-0.917:ℚ)<lower 0.4 ∧ upper 0.45 < -0.798 ∧ upper 1.55<0.439 ∧ upper 2<0.694 := by native_decide
  exact ⟨(by simpa only [Rat.cast_neg,Rat.cast_ofScientific] using (Rat.cast_lt (K:=ℝ)).mpr P.1 : (-0.917:ℝ)<(lower 0.4:ℝ)).trans_le (by exact_mod_cast A.1),
    (by exact_mod_cast B.2 : log (0.45:ℝ)≤(upper 0.45:ℝ)).trans_lt (by simpa only [Rat.cast_neg,Rat.cast_ofScientific] using (Rat.cast_lt (K:=ℝ)).mpr P.2.1),
    (by exact_mod_cast C.2 : log (1.55:ℝ)≤(upper 1.55:ℝ)).trans_lt (by simpa only [Rat.cast_ofScientific] using (Rat.cast_lt (K:=ℝ)).mpr P.2.2.1),
    (by exact_mod_cast D.2 : log (2:ℝ)≤(upper 2:ℝ)).trans_lt (by simpa only [Rat.cast_ofScientific] using (Rat.cast_lt (K:=ℝ)).mpr P.2.2.2)⟩

theorem fpos {u : ℝ} (U : u∈Ico (0.55:ℝ) 1) : 0<f u := by
  obtain ⟨L4,L45,L155,_⟩ := numeric_logs
  have F55 : (0.029:ℝ)<f 0.55 := by
    unfold f
    norm_num1
    linarith only [L45,L155]
  have FK : MonotoneOn (fun z : ℝ=>f z+0.03*z) (Icc 0.55 0.6) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro z Z
      have DZ := fd (show z∈Ioo (0:ℝ) 1 from ⟨by linarith [Z.1],by linarith [Z.2]⟩)
      exact (DZ.add ((hasDerivAt_id z).const_mul (0.03:ℝ))).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      intro z Z
      have DZ := fd (show z∈Ioo (0:ℝ) 1 from ⟨by linarith [Z.1],by linarith [Z.2]⟩)
      exact (DZ.add ((hasDerivAt_id z).const_mul (0.03:ℝ))).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro z Z
      have DZ := fd (show z∈Ioo (0:ℝ) 1 from ⟨by linarith [Z.1],by linarith [Z.2]⟩)
      have DD : HasDerivAt (fun z=>f z+0.03*z) (fp z+0.03) z := by
        simpa using DZ.add ((hasDerivAt_id z).const_mul (0.03:ℝ))
      rw [DD.deriv]
      have L := log_le_log (by norm_num : (0:ℝ)<0.4) (show (0.4:ℝ)≤1-z by linarith [Z.2])
      have I : (1/(4*(1-0.55)):ℝ)≤1/(4*(1-z)) := by
        apply one_div_le_one_div_of_le (by linarith [Z.2])
        linarith [Z.1]
      have J : (1/(1+z):ℝ)≤1/(1+0.55) := by
        apply one_div_le_one_div_of_le (by norm_num)
        linarith [Z.1]
      unfold fp
      norm_num [div_eq_mul_inv,mul_inv_rev] at I J ⊢
      linarith only [I,J,L,L4]
  have Low (z : ℝ) (Z : z∈Icc (0.55:ℝ) 0.6) : 0<f z := by
    have H := FK (show (0.55:ℝ)∈Icc 0.55 0.6 by norm_num) Z Z.1
    change f 0.55+0.03*0.55 ≤ f z+0.03*z at H
    linarith only [H,F55,Z.2]
  by_cases K : u≤0.6
  · exact Low u ⟨U.1,K⟩
  have FM : MonotoneOn fp (Ico 0.6 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
    · intro z Z
      exact (fpd (show z∈Ioo (0:ℝ) 1 from ⟨by linarith [Z.1],Z.2⟩)).continuousAt.continuousWithinAt
    · rw [interior_Ico]
      exact fun z Z=>(fpd (show z∈Ioo (0:ℝ) 1 from ⟨by linarith [Z.1],Z.2⟩)).differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      intro z Z
      rw [(fpd (show z∈Ioo (0:ℝ) 1 from ⟨by linarith [Z.1],Z.2⟩)).deriv]
      have NN : 3*z^3+8*z^2-9*z+2 =
        0.128+3.84*(z-0.6)+13.4*(z-0.6)^2+3*(z-0.6)^3 := by ring
      rw [NN]
      have H : 0≤z-0.6 := sub_nonneg.mpr Z.1.le
      exact div_nonneg (by positivity) (by positivity)
  have FP6 : 0<fp (0.6:ℝ) := by
    unfold fp
    norm_num1
    linarith only [L4]
  have Fm : MonotoneOn f (Ico 0.6 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
    · intro z Z
      exact (fd (show z∈Ioo (0:ℝ) 1 from ⟨by linarith [Z.1],Z.2⟩)).continuousAt.continuousWithinAt
    · rw [interior_Ico]
      exact fun z Z=>(fd (show z∈Ioo (0:ℝ) 1 from ⟨by linarith [Z.1],Z.2⟩)).differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      intro z Z
      rw [(fd (show z∈Ioo (0:ℝ) 1 from ⟨by linarith [Z.1],Z.2⟩)).deriv]
      exact FP6.le.trans (FM (by norm_num) ⟨Z.1.le,Z.2⟩ Z.1.le)
  exact (Low 0.6 (by norm_num)).trans_le (Fm (by norm_num) ⟨le_of_not_ge K,U.2⟩ (le_of_not_ge K))

theorem actual_B10_count_slope_ratio {u : ℝ} (U : u∈Ico (0.55:ℝ) 1) :
    u*(-log (1-u))/(-log (1-u^2)) ≤ 4/3 := by
  have A : 0<1-u := sub_pos.mpr U.2
  have B : 0<1+u := by linarith [U.1]
  have C : 0<u := by linarith [U.1]
  have F := fpos U
  have D : 0 < -log (1-u^2) := neg_pos.mpr (log_neg (by nlinarith [mul_pos A B]) (by nlinarith [sq_pos_of_pos C]))
  apply (div_le_iff₀ D).mpr
  rw [show 1-u^2=(1-u)*(1+u) by ring,log_mul A.ne' B.ne']
  unfold f at F
  linarith only [F]

noncomputable def Da := sourceA-(0.12875:ℝ)

theorem numeric_sourceA : sourceA < (0.5525:ℝ) := by
  have H₄ := bounded_h (1/4:ℚ) (by native_decide)
  have H₈ := bounded_h (1/8:ℚ) (by native_decide)
  have LD := directed_log (2:ℚ) (by norm_num) (by native_decide)
  have P : (0.03:ℚ)*Hhi (1/4)+0.97*Hhi (1/8)<0.5525*lower 2 := by native_decide
  have Q : (0.03:ℝ)*(Hhi (1/4):ℝ)+0.97*(Hhi (1/8):ℝ)<0.5525*(lower 2:ℝ) := by
    simpa only [Rat.cast_mul,Rat.cast_add,Rat.cast_ofScientific] using (Rat.cast_lt (K:=ℝ)).mpr P
  have L : (0:ℝ)<log 2 := log_pos (by norm_num)
  unfold sourceA
  apply (div_lt_iff₀ L).mpr
  push_cast at H₄ H₈ LD
  rw [FranklV22ShiftLateScalar.h_eq_bin,←bitEntropy_eq_bin] at H₄ H₈
  linarith only [H₄.2,H₈.2,LD.1,Q]

noncomputable def edgeD (u : ℝ) :=
  Da*log (u/(1-u))+sourceA*log 2+
    0.03*(1/4)*log ((1+(1-2*(1/4))*u)/(2*(1/4)+(1-2*(1/4))*u))+
    0.97*(1/8)*log ((1+(1-2*(1/8))*u)/(2*(1/8)+(1-2*(1/8))*u))

theorem edge_log_le_log4 {u a : ℝ} (U : u∈Ioo (0:ℝ) 1) (A : a∈Icc (1/8:ℝ) (1/4)) :
    log ((1+(1-2*a)*u)/(2*a+(1-2*a)*u))≤log 4 := by
  have h : 0≤(1-2*a)*u := mul_nonneg (by linarith [A.2]) U.1.le
  have d : 0<2*a+(1-2*a)*u := by linarith [A.1]
  apply log_le_log (div_pos (by linarith) d)
  apply (div_le_iff₀ d).mpr
  nlinarith only [A.1,h]

/-- The B.10 count-price loss, with the literal mixed channels and the
lower calibration floor 0.58. This theorem covers the positive-slope
portion (u at least 0.55); the interior branch pays no slope loss. -/
theorem actual_B10_positive_count_slope_price {u ell : ℝ}
    (U : u∈Ico (0.55:ℝ) 1) (L : (0.58:ℝ)≤ell) :
    max 0 (edgeD u-ell) * FranklV22YZB18SharpDisplacement.coeff (u^2) < 0.565 := by
  have D0 : 0 ≤ Da := sub_nonneg.mpr sourceA_above_weighted_trigger
  have S := numeric_sourceA
  have LOG := numeric_logs.2.2.2
  have L2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  have L4 : log (4:ℝ)=2*log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow]
    norm_num
  have H : sourceA*log 2+(0.12875:ℝ)*log 4 < 0.58 := by
    rw [L4]
    have X := mul_le_mul_of_nonneg_right S.le L2.le
    linarith only [X,LOG]
  have U0 : 0<u := by linarith [U.1]
  have U1 : 0<1-u := sub_pos.mpr U.2
  have L₄ := edge_log_le_log4 ⟨U0,U.2⟩ (show (1/4:ℝ)∈Icc (1/8:ℝ) (1/4) by norm_num)
  have L₈ := edge_log_le_log4 ⟨U0,U.2⟩ (show (1/8:ℝ)∈Icc (1/8:ℝ) (1/4) by norm_num)
  have K : edgeD u-ell ≤ Da*(-log (1-u)) := by
    unfold edgeD
    rw [log_div U0.ne' U1.ne']
    have Z := mul_nonpos_of_nonneg_of_nonpos D0 (log_nonpos U0.le U.2.le)
    linarith only [H,L,L₄,L₈,Z]
  have LDL : 0 ≤ Da*(-log (1-u)) := mul_nonneg D0 (neg_nonneg.mpr (log_nonpos U1.le (by linarith)))
  have Q : 0 < -log (1-u^2) := by
    apply neg_pos.mpr
    exact log_neg (by nlinarith [mul_pos U1 (show 0<1+u by linarith)]) (by nlinarith)
  have C0 : 0≤FranklV22YZB18SharpDisplacement.coeff (u^2) := div_nonneg (sqrt_nonneg _) Q.le
  calc
    _ ≤ Da*(-log (1-u))*FranklV22YZB18SharpDisplacement.coeff (u^2) :=
      mul_le_mul_of_nonneg_right (max_le LDL K) C0
    _ = Da*(u*(-log (1-u))/(-log (1-u^2))) := by
      unfold FranklV22YZB18SharpDisplacement.coeff
      rw [sqrt_sq U0.le]
      ring
    _ ≤ Da*(4/3) := mul_le_mul_of_nonneg_left (actual_B10_count_slope_ratio U) D0
    _ < 0.565 := by unfold Da; linarith only [S]

theorem actual_B10_count_reserve_after_slope_loss :
    (8.14:ℝ)+0.565 < originalB-sourceA := by
  have H := numeric_sourceA
  unfold originalB sourceT sourceν
  norm_num [FranklV22YZEarlyRawTransfer.sourceΓ,FranklV22YZEarlyRawTransfer.sourceS]
  linarith only [H]

end FranklV22YZB18SlopePrice
#print axioms FranklV22YZB18SlopePrice.actual_B10_count_slope_ratio
#print axioms FranklV22YZB18SlopePrice.actual_B10_positive_count_slope_price
#print axioms FranklV22YZB18SlopePrice.actual_B10_count_reserve_after_slope_loss

