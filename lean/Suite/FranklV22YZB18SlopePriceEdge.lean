import Suite.FranklV22YZB18SlopePriceFull
import Suite.FranklV22YZB18LiteralIdentity

namespace FranklV22YZB18SlopePrice
open Real Set
open FranklV22YZEarlyRawTransfer (sourceA)

theorem actual_K0_edge_derivative {u : ℝ} (U : u∈Ioo (0:ℝ) 1) :
    HasDerivAt (FranklV22YZB18LiteralIdentity.K0 (u^2)) (edgeD u) (2*u*(1-u)) := by
  have step (a : ℝ) (A : a∈Icc (1/8:ℝ) (1/4)) :
      HasDerivAt (fun t=>FranklV10MaskedConstants.bitEntropy (u^2+a*t))
        (a*(-log (u/(1-u))+
          log ((1+(1-2*a)*u)/(2*a+(1-2*a)*u)))) (2*u*(1-u)) := by
    have U1 := sub_pos.mpr U.2
    have au : 0≤(1-2*a)*u := mul_nonneg (by linarith [A.2]) U.1.le
    have za : 0<2*a+(1-2*a)*u := by linarith [A.1]
    have zb : 0<1+(1-2*a)*u := by linarith
    have Z : u^2+a*(2*u*(1-u)) = u*(2*a+(1-2*a)*u) := by ring
    have Z' : 1-(u^2+a*(2*u*(1-u)))=(1-u)*(1+(1-2*a)*u) := by ring
    have qp : 0<u^2+a*(2*u*(1-u)) := Z.symm.trans_gt (mul_pos U.1 za)
    have ql : u^2+a*(2*u*(1-u))<1 := sub_pos.mp (Z'.symm.trans_gt (mul_pos U1 zb))
    have T := ((hasDerivAt_id (2*u*(1-u))).const_mul a).const_add (u^2)
    have H := (FranklV10MaskedCurvature.bitEntropy_deriv qp ql).comp (2*u*(1-u)) T
    convert H using 1
    simp only [id_eq,mul_one,FranklV10MaskedCurvature.entropySlope]
    rw [Z',Z,log_mul U1.ne' zb.ne',log_mul U.1.ne' za.ne',
      log_div U.1.ne' U1.ne',log_div zb.ne' za.ne']
    ring
  have U1 := sub_pos.mpr U.2
  have U2 : 0<1+u := by linarith [U.1]
  have P : 0<1-u^2 := by nlinarith [mul_pos U1 U2]
  have V : (2*u*(1-u))/(1-u^2)=2*u/(1+u) := by
    field_simp [P.ne',U2.ne']
    ring
  have V0 : 0<2*u*(1-u)/(1-u^2) := div_pos (mul_pos (mul_pos (by norm_num) U.1) U1) P
  have V1 : 2*u*(1-u)/(1-u^2)<1 := by
    rw [V]
    exact (div_lt_iff₀ U2).mpr (by linarith [U.2])
  have EV : FranklV10MaskedCurvature.entropySlope (2*u*(1-u)/(1-u^2)) =
      -(log (u/(1-u))+log 2) := by
    unfold FranklV10MaskedCurvature.entropySlope
    rw [V,show 1-2*u/(1+u)=(1-u)/(1+u) by field_simp [U2.ne']; ring,
      log_div U1.ne' U2.ne',log_div (mul_ne_zero (by norm_num) U.1.ne') U2.ne',
      log_mul (by norm_num) U.1.ne',log_div U.1.ne' U1.ne']
    ring
  have H := ((FranklV10MaskedCurvature.bitEntropy_deriv V0 V1).comp (2*u*(1-u))
    ((hasDerivAt_id (2*u*(1-u))).div_const (1-u^2))).const_mul (1-u^2)
  have HC := ((step (1/4) (by norm_num)).const_mul (0.03:ℝ)).add
    ((step (1/8) (by norm_num)).const_mul (0.97:ℝ))
  convert HC.sub (H.const_mul sourceA) using 1
  simp only [Function.comp_def,id_eq,EV]
  unfold edgeD Da
  field_simp [P.ne']
  ring

theorem actual_B10_W_edge_displacement_price {u ell : ℝ}
    (U : u∈Ioo (0:ℝ) 1) (L : (0.58:ℝ)≤ell) :
    max 0 (deriv (FranklV22YZB18LiteralIdentity.W ell (u^2)) (2*u*(1-u)))*
      FranklV22YZB18SharpDisplacement.coeff (u^2)<0.565 := by
  have H := (actual_K0_edge_derivative U).sub ((hasDerivAt_id (2*u*(1-u))).const_mul ell)
  have D : HasDerivAt (FranklV22YZB18LiteralIdentity.W ell (u^2)) (edgeD u-ell) (2*u*(1-u)) := by
    simpa [FranklV22YZB18LiteralIdentity.W] using H
  rw [D.deriv]
  exact actual_B10_full_displacement_price U L

end FranklV22YZB18SlopePrice
#print axioms FranklV22YZB18SlopePrice.actual_B10_W_edge_displacement_price

