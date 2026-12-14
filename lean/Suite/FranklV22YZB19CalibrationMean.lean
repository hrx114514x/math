import Suite.FranklV22YZB19ActualCalibrationWindow
namespace FranklV22YZB19CalibrationMean
open Real Set
open FranklV22YZB18CalibratedCountEndpoints (calibration ellAt calibration_legal)
open FranklV22YZB19ActualCalibrationWindow (calibration_mono sourceA_lower)
open FranklV22YZB18CountConvexity
open FranklV22YZB18LiteralIdentity (K0 W)
open FranklV22YZB18SlopePrice (Da numeric_sourceA)
open FranklV22YZEarlyRawTransfer (sourceA)

theorem calibration_derivative {m q : ℝ} (M : 0<m) (Q : 0<q) :
    HasDerivAt (fun u=>calibration u q) (2*q^2/(m+q)^2) m := by
  have H := (((hasDerivAt_id m).const_mul (2:ℝ)).mul_const q).div
    ((hasDerivAt_id m).add_const q) (add_pos M Q).ne'
  convert H using 1
  simp only [id_eq]
  ring

theorem original_B19g_ell_derivative {m q : ℝ}
    (M : m∈Icc (0.6112:ℝ) 0.640) (Q : q∈Icc (0.629:ℝ) 0.800) :
    ∃ d : ℝ, d∈Ioo (0:ℝ) 1.8 ∧ HasDerivAt (fun u=>ellAt u q) d m := by
  have M' : m∈Ioo (0:ℝ) 1 := ⟨by linarith [M.1],by linarith [M.2]⟩
  have Q' : q∈Ioo (0:ℝ) 1 := ⟨by linarith [Q.1],by linarith [Q.2]⟩
  let t := calibration m q
  have T : t∈Ioo (0:ℝ) 1 := calibration_legal M' Q'
  have TL : (0.619:ℝ)≤t :=
    (show (0.619:ℝ)≤calibration 0.6112 0.629 by norm_num [calibration]).trans
      (calibration_mono (by norm_num) (by norm_num) M.1 Q.1)
  have TU : t≤(0.712:ℝ) :=
    (calibration_mono M'.1 Q'.1 M.2 Q.2).trans
      (show calibration 0.640 0.800≤(0.712:ℝ) by norm_num [calibration])
  have P0 : (0:ℝ)∈Ico 0 1 := by norm_num
  have T' : t∈Ioo (0:ℝ) (1-0) := by simpa using T
  have D := W_second (ell:=0) P0 T'
  have E : W 0 0 = K0 0 := by funext y; simp [W]
  have C := original_W_count_curvature (ell:=0) P0 T'
  have C' : Da/((1-0)*vv 0 t*(1-vv 0 t))≤second 0 t := by
    have G := C.2
    change _≤deriv (deriv (W 0 0)) t at G
    rwa [D.deriv] at G
  have D0 : 0<Da := by unfold Da; linarith only [sourceA_lower]
  have V := vv_legal P0 T'
  have Dpos : 0<second 0 t := (div_pos D0 (mul_pos (mul_pos (by norm_num) V.1) (sub_pos.mpr V.2))).trans_le C'
  have Tprod : (0.2:ℝ)<t*(1-t) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr TL) (sub_nonneg.mpr TU),TU]
  have Dbd : second 0 t<0.5525/0.2 := by
    have S : second 0 t≤sourceA/(t*(1-t)) := by
      unfold second vv
      simp only [sub_zero,div_one,one_mul]
      have P4 := pt_legal P0 (show (1/4:ℝ)∈Ioo 0 1 by norm_num) T'
      have P8 := pt_legal P0 (show (1/8:ℝ)∈Ioo 0 1 by norm_num) T'
      have F4 : 0≤(0.03:ℝ)*(1/4)^2/(pt 0 (1/4) t*(1-pt 0 (1/4) t)) := div_nonneg (by norm_num) (mul_nonneg P4.1.le (sub_nonneg.mpr P4.2.le))
      have F8 : 0≤(0.97:ℝ)*(1/8)^2/(pt 0 (1/8) t*(1-pt 0 (1/8) t)) := div_nonneg (by norm_num) (mul_nonneg P8.1.le (sub_nonneg.mpr P8.2.le))
      linarith only [F4,F8]
    apply S.trans_lt
    apply (div_lt_div_iff₀ (by linarith only [Tprod]) (by norm_num : (0:ℝ)<0.2)).mpr
    nlinarith only [numeric_sourceA,Tprod]
  have Qratio : q/(m+q)≤1/1.764 := by
    apply (div_le_div_iff₀ (add_pos M'.1 Q'.1) (by norm_num : (0:ℝ)<1.764)).mpr
    linarith only [M.1,Q.2]
  have VQ : 0<q/(m+q) := div_pos Q'.1 (add_pos M'.1 Q'.1)
  have Factor : 2*q^2/(m+q)^2 < (0.644:ℝ) := by
    rw [mul_div_assoc,←div_pow]
    have B := (sq_le_sq₀ VQ.le (by norm_num : (0:ℝ)≤1/1.764)).mpr Qratio
    linarith only [B]
  have Fpos : 0<2*q^2/(m+q)^2 := div_pos (mul_pos (by norm_num) (sq_pos_of_pos Q'.1)) (sq_pos_of_pos (add_pos M'.1 Q'.1))
  refine ⟨second 0 t*(2*q^2/(m+q)^2),
    ⟨mul_pos Dpos Fpos,?_⟩,?_⟩
  · have H := (mul_lt_mul_of_pos_right Dbd Fpos).trans
      (mul_lt_mul_of_pos_left Factor (by norm_num : (0:ℝ)<0.5525/0.2))
    exact H.trans (by norm_num)
  · rw [E] at D
    exact D.comp m (calibration_derivative M'.1 Q'.1)

end FranklV22YZB19CalibrationMean
#print axioms FranklV22YZB19CalibrationMean.original_B19g_ell_derivative

namespace FranklV22YZB19CalibrationMean
open Real Set
open FranklV22YZB18CalibratedCountEndpoints (ellAt)

theorem original_B19g_closed_mean_calibration {a b q : ℝ}
    (A : a∈Icc (0.6112:ℝ) 0.640) (B : b∈Icc (0.6112:ℝ) 0.640)
    (Q : q∈Icc (0.629:ℝ) 0.800) (AB : a≤b) :
    0≤ellAt b q-ellAt a q ∧ ellAt b q-ellAt a q≤1.8*(b-a) := by
  rcases AB.eq_or_lt with rfl|AB
  · simp
  let f := fun u=>ellAt u q
  have D (u : ℝ) (U : u∈Icc a b) :=
    original_B19g_ell_derivative ⟨A.1.trans U.1,U.2.trans B.2⟩ Q
  obtain ⟨u,U,H⟩ := exists_deriv_eq_slope f AB
    (fun u U=>(D u U).choose_spec.2.continuousAt.continuousWithinAt)
    (fun u U=>(D u ⟨U.1.le,U.2.le⟩).choose_spec.2.differentiableAt.differentiableWithinAt)
  obtain ⟨d,C,F⟩ := D u ⟨U.1.le,U.2.le⟩
  change HasDerivAt f d u at F
  rw [F.deriv] at H
  have E := (eq_div_iff (sub_pos.mpr AB).ne').mp H
  change d*(b-a)=ellAt b q-ellAt a q at E
  rw [←E]
  exact ⟨mul_nonneg C.1.le (sub_nonneg.mpr AB.le),
    mul_le_mul_of_nonneg_right C.2.le (sub_nonneg.mpr AB.le)⟩
end FranklV22YZB19CalibrationMean
#print axioms FranklV22YZB19CalibrationMean.original_B19g_closed_mean_calibration
