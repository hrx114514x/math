import Suite.FranklV22YZB18SlopePrice

namespace FranklV22YZB18SlopePrice
open Real Set
open FranklV22ShiftRatLog (lower upper normalized directed_log)
open FranklV22ShiftRatEntropy (Hhi bounded_h)
open FranklV22YZEarlyRawTransfer (sourceA sourceT sourceν bitEntropy_eq_bin)
open FranklV22YZLateS30RawAccount (originalB sourceA_above_weighted_trigger)

theorem edgeD_cutoff : edgeD (0.55:ℝ)<0.58 := by
  have H := numeric_sourceA
  have L2 := numeric_logs.2.2.2
  have B0 : 0≤Da := sub_nonneg.mpr sourceA_above_weighted_trigger
  have K1 := directed_log (11/9:ℚ) (by norm_num) (by native_decide)
  have K2 := directed_log (51/31:ℚ) (by norm_num) (by native_decide)
  have K3 := directed_log (113/53:ℚ) (by norm_num) (by native_decide)
  have N : upper (11/9)<0.201 ∧ upper (51/31)<0.498 ∧ upper (113/53)<0.758 := by native_decide
  have L1 : log (11/9:ℝ)<0.201 := by
    apply lt_of_le_of_lt (show log (11/9:ℝ)≤(upper (11/9):ℝ) by simpa only [Rat.cast_div,Rat.cast_ofNat] using K1.2)
    simpa only [Rat.cast_ofScientific] using (Rat.cast_lt (K:=ℝ)).mpr N.1
  have Lb : log (51/31:ℝ)<0.498 := by
    apply lt_of_le_of_lt (show log (51/31:ℝ)≤(upper (51/31):ℝ) by simpa only [Rat.cast_div,Rat.cast_ofNat] using K2.2)
    simpa only [Rat.cast_ofScientific] using (Rat.cast_lt (K:=ℝ)).mpr N.2.1
  have Lc : log (113/53:ℝ)<0.758 := by
    apply lt_of_le_of_lt (show log (113/53:ℝ)≤(upper (113/53):ℝ) by simpa only [Rat.cast_div,Rat.cast_ofNat] using K3.2)
    simpa only [Rat.cast_ofScientific] using (Rat.cast_lt (K:=ℝ)).mpr N.2.2
  have P : Da*log (11/9:ℝ) ≤ Da*0.201 := mul_le_mul_of_nonneg_left L1.le B0
  have B : sourceA*log (2:ℝ) ≤ sourceA*0.694 :=
    mul_le_mul_of_nonneg_left L2.le FranklV22YZEarlyRawTransfer.sourceA_nonneg
  have E1 : (0.55:ℝ)/(1-0.55)=11/9 := by norm_num
  have E2 : ((1+(1-2*(1/4:ℝ))*0.55)/(2*(1/4)+(1-2*(1/4))*0.55))=51/31 := by norm_num
  have E3 : ((1+(1-2*(1/8:ℝ))*0.55)/(2*(1/8)+(1-2*(1/8))*0.55))=113/53 := by norm_num
  unfold edgeD
  rw [E1,E2,E3]
  unfold Da at P ⊢
  linarith only [H,P,B,Lb,Lc]

theorem sourceA_gt_twice_trigger : (0.2575:ℝ)<sourceA := by
  have K : (3/8:ℝ)*log 2 ≤ FranklV10MaskedConstants.bitEntropy (1/8) := by
    have D : log (1/8:ℝ)= -3*log 2 := by
      rw [one_div,log_inv,show (8:ℝ)=2^3 by norm_num,log_pow]
      norm_num
    unfold FranklV10MaskedConstants.bitEntropy FranklV10Coupling.entropyTerm
    rw [D]
    have A := log_nonpos (by norm_num : (0:ℝ)≤1-1/8) (by norm_num : (1-1/8:ℝ)≤1)
    linarith only [A]
  have X := Real.binEntropy_nonneg (p:=1/4) (by norm_num) (by norm_num)
  rw [←bitEntropy_eq_bin] at X
  have L : (0:ℝ)<log 2 := log_pos (by norm_num)
  unfold sourceA
  apply (lt_div_iff₀ L).mpr
  linarith only [K,X,L]

theorem edgeD_mono : MonotoneOn edgeD (Ioo (0:ℝ) 1) := by
  intro u U v V H
  have L1 := log_le_log U.1 H
  have L2 := log_le_log (sub_pos.mpr V.2) (show 1-v≤1-u by linarith)
  have bpos (a : ℝ) (A : a∈Icc (1/8:ℝ) (1/4)) : 0≤1-2*a := by linarith [A.2]
  have aux (a : ℝ) (A : a∈Icc (1/8:ℝ) (1/4)) :
      log ((1+(1-2*a)*u)/(2*a+(1-2*a)*u))+log u ≤
      log ((1+(1-2*a)*v)/(2*a+(1-2*a)*v))+log v := by
    let b := 1-2*a
    have b0 : 0≤b := bpos a A
    have pU : 0≤b*u := mul_nonneg b0 U.1.le
    have pV : 0≤b*v := mul_nonneg b0 V.1.le
    have dU : 0<2*a+b*u := by linarith [A.1]
    have dV : 0<2*a+b*v := by linarith [A.1]
    have tU : 0<1+b*u := by linarith
    have tV : 0<1+b*v := by linarith
    change log ((1+b*u)/(2*a+b*u))+log u ≤ log ((1+b*v)/(2*a+b*v))+log v
    rw [←log_mul (div_pos tU dU).ne' U.1.ne',←log_mul (div_pos tV dV).ne' V.1.ne']
    apply log_le_log (mul_pos (div_pos tU dU) U.1)
    have F : u/(2*a+b*u) ≤ v/(2*a+b*v) := by
      apply (div_le_div_iff₀ dU dV).mpr
      nlinarith only [mul_nonneg (show 0≤a by linarith [A.1]) (sub_nonneg.mpr H)]
    have W : 1+b*u ≤ 1+b*v := add_le_add_left (mul_le_mul_of_nonneg_left H b0) 1
    have X := mul_le_mul W F (div_nonneg U.1.le dU.le) tV.le
    calc
      _ = (1+b*u)*(u/(2*a+b*u)) := by ring
      _ ≤ _ := X
      _ = _ := by ring
  have X := aux (1/4) (by norm_num)
  have Y := aux (1/8) (by norm_num)
  have A : 0≤Da-0.12875 := by unfold Da; linarith [sourceA_gt_twice_trigger]
  have B : 0≤Da := sub_nonneg.mpr sourceA_above_weighted_trigger
  have P := mul_le_mul_of_nonneg_left L1 A
  have Q := mul_le_mul_of_nonneg_left L2 B
  unfold edgeD
  rw [log_div U.1.ne' (sub_pos.mpr U.2).ne',log_div V.1.ne' (sub_pos.mpr V.2).ne']
  linarith only [P,Q,X,Y]

theorem actual_B10_full_displacement_price {u ell : ℝ}
    (U : u∈Ioo (0:ℝ) 1) (L : (0.58:ℝ)≤ell) :
    max 0 (edgeD u-ell)*FranklV22YZB18SharpDisplacement.coeff (u^2)<0.565 := by
  by_cases C : (0.55:ℝ)≤u
  · exact actual_B10_positive_count_slope_price ⟨C,U.2⟩ L
  · have A := edgeD_mono U (show (0.55:ℝ)∈Ioo 0 1 by norm_num) (le_of_not_ge C)
    have B := A.trans_lt edgeD_cutoff
    rw [max_eq_left (sub_nonpos.mpr (B.le.trans L)),zero_mul]
    norm_num

end FranklV22YZB18SlopePrice
#print axioms FranklV22YZB18SlopePrice.actual_B10_full_displacement_price

