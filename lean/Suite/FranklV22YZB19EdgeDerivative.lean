import Suite.FranklV22YZB18SlopePriceEdge
import Suite.FranklV22YZB18CountConvexity

namespace FranklV22YZB19EdgeDerivative
open Real Set
open FranklV10MaskedConstants (bitEntropy)
open FranklV10MaskedCurvature (entropySlope bitEntropy_deriv entropySlope_deriv)
open FranklV22YZEarlyRawTransfer (sourceA bitEntropy_eq_bin)
open FranklV22YZB18LiteralIdentity (W K0)
open FranklV22YZLateB18CountInterface (edge)
open FranklV22YZB18SlopePrice (edgeD actual_K0_edge_derivative)
open FranklV22YZB18CountConvexity (pt vv first W_first)

noncomputable def edgeSlope (p : ℝ) := 1/√p-2
noncomputable def edgeSecond (p : ℝ) := -(1/(2*√p*p))
noncomputable def edgeW (ell p : ℝ) := W ell p (edge p)
noncomputable def edgeV (p : ℝ) := vv p (edge p)
noncomputable def B40 (p : ℝ) :=
  sourceA*(edgeSlope p+edgeV p)^2/((1-p)*edgeV p*(1-edgeV p))-
    0.03*(1+(1/4)*edgeSlope p)^2/(pt p (1/4) (edge p)*(1-pt p (1/4) (edge p)))-
    0.97*(1+(1/8)*edgeSlope p)^2/(pt p (1/8) (edge p)*(1-pt p (1/8) (edge p)))

theorem edge_p_deriv {p : ℝ} (P : 0<p) : HasDerivAt edge (edgeSlope p) p := by
  convert (((hasDerivAt_sqrt P.ne').const_mul 2).sub ((hasDerivAt_id p).const_mul 2)) using 1
  simp only [edgeSlope,mul_one]
  field_simp [(sqrt_pos.mpr P).ne'] <;> ring

theorem edge_slope_deriv {p : ℝ} (P : 0<p) :
    HasDerivAt edgeSlope (edgeSecond p) p := by
  convert ((hasDerivAt_const p (1:ℝ)).div (hasDerivAt_sqrt P.ne') (sqrt_pos.mpr P).ne').sub_const 2 using 1
  simp only [edgeSecond]
  rw [sq_sqrt P.le]
  ring

theorem edge_interior {p : ℝ} (P : p∈Ioo (0:ℝ) 1) :
    edge p∈Ioo (0:ℝ) (1-p) := by
  have U : √p∈Ioo (0:ℝ) 1 := ⟨sqrt_pos.2 P.1,by simpa only [sqrt_one] using sqrt_lt_sqrt P.1.le P.2⟩
  have X := sq_sqrt P.1.le
  have H := mul_pos (mul_pos (by norm_num : (0:ℝ)<2) U.1) (sub_pos.mpr U.2)
  have Q := sq_pos_of_pos (sub_pos.mpr U.2)
  unfold edge
  constructor <;> nlinarith only [H,Q,X]

theorem edgeV_eq {p : ℝ} (P : p∈Ioo (0:ℝ) 1) : edgeV p=2*√p/(1+√p) := by
  have U : 0<1+√p := by positivity
  unfold edgeV vv edge
  field_simp [(sub_pos.mpr P.2).ne',U.ne']
  have H : √p*(√p)^2=√p*p := congrArg (fun z=>√p*z) (sq_sqrt P.1.le)
  nlinarith only [sq_sqrt P.1.le,H]

theorem edgeV_deriv {p : ℝ} (P : p∈Ioo (0:ℝ) 1) :
    HasDerivAt edgeV ((edgeSlope p+edgeV p)/(1-p)) p := by
  have H := (edge_p_deriv P.1).div ((hasDerivAt_id p).const_sub (1:ℝ)) (sub_pos.mpr P.2).ne'
  convert H using 1
  simp only [edgeV,vv,id_eq]
  field_simp [(sub_pos.mpr P.2).ne'] <;> ring <;> simp

noncomputable def zEdge (a p : ℝ) := pt p a (edge p)
noncomputable def zPrime (a p : ℝ) := 1+a*edgeSlope p

theorem z_deriv {p : ℝ} (P : 0<p) (a : ℝ) : HasDerivAt (zEdge a) (zPrime a p) p := by
  exact (hasDerivAt_id p).add ((edge_p_deriv P).const_mul a)
theorem zPrime_deriv {p : ℝ} (P : 0<p) (a : ℝ) :
    HasDerivAt (zPrime a) (a*edgeSecond p) p := by
  exact ((edge_slope_deriv P).const_mul a).const_add (1:ℝ)

noncomputable def g1 (ell p : ℝ) :=
  0.03*(entropySlope (zEdge (1/4) p)*zPrime (1/4) p)+
    0.97*(entropySlope (zEdge (1/8) p)*zPrime (1/8) p)-
    sourceA*(-bitEntropy (edgeV p)+entropySlope (edgeV p)*(edgeSlope p+edgeV p))-
    ell*edgeSlope p

theorem edgeW_deriv {p ell : ℝ} (P : p∈Ioo (0:ℝ) 1) :
    HasDerivAt (edgeW ell) (g1 ell p) p := by
  have v := FranklV22YZB18CountConvexity.vv_legal ⟨P.1.le,P.2⟩ (edge_interior P)
  have z4 := FranklV22YZB18CountConvexity.pt_legal ⟨P.1.le,P.2⟩ (show (1/4:ℝ)∈Ioo 0 1 by norm_num) (edge_interior P)
  have z8 := FranklV22YZB18CountConvexity.pt_legal ⟨P.1.le,P.2⟩ (show (1/8:ℝ)∈Ioo 0 1 by norm_num) (edge_interior P)
  have A := ((bitEntropy_deriv z4.1 z4.2).comp p (z_deriv P.1 (1/4))).const_mul (0.03:ℝ)
  have B := ((bitEntropy_deriv z8.1 z8.2).comp p (z_deriv P.1 (1/8))).const_mul (0.97:ℝ)
  have C := (((hasDerivAt_id p).const_sub (1:ℝ)).mul ((bitEntropy_deriv v.1 v.2).comp p (edgeV_deriv P))).const_mul sourceA
  convert ((A.add B).sub C).sub ((edge_p_deriv P.1).const_mul ell) using 1
  · simp only [g1,id_eq,Function.comp_apply,zEdge,edgeV]
    field_simp [(sub_pos.mpr P.2).ne']

theorem edgeW_deriv2 {p ell : ℝ} (P : p∈Ioo (0:ℝ) 1) :
    HasDerivAt (deriv (edgeW ell)) (B40 p+(edgeD (√p)-ell)*edgeSecond p) p := by
  have v := FranklV22YZB18CountConvexity.vv_legal ⟨P.1.le,P.2⟩ (edge_interior P)
  have z4 := FranklV22YZB18CountConvexity.pt_legal ⟨P.1.le,P.2⟩ (show (1/4:ℝ)∈Ioo 0 1 by norm_num) (edge_interior P)
  have z8 := FranklV22YZB18CountConvexity.pt_legal ⟨P.1.le,P.2⟩ (show (1/8:ℝ)∈Ioo 0 1 by norm_num) (edge_interior P)
  have A := (((entropySlope_deriv z4.1 z4.2).comp p (z_deriv P.1 (1/4))).mul
    (zPrime_deriv P.1 (1/4))).const_mul (0.03:ℝ)
  have B := (((entropySlope_deriv z8.1 z8.2).comp p (z_deriv P.1 (1/8))).mul
    (zPrime_deriv P.1 (1/8))).const_mul (0.97:ℝ)
  have V := edgeV_deriv P
  have C1 := ((bitEntropy_deriv v.1 v.2).comp p V).neg
  have C2 := ((entropySlope_deriv v.1 v.2).comp p V).mul ((edge_slope_deriv P.1).add V)
  have H : HasDerivAt (g1 ell) (B40 p+(edgeD (√p)-ell)*edgeSecond p) p := by
    have E := sq_sqrt P.1.le
    have U : √p∈Ioo (0:ℝ) 1 := ⟨sqrt_pos.2 P.1,by simpa only [sqrt_one] using sqrt_lt_sqrt P.1.le P.2⟩
    have F : 2*√p*(1-√p)=edge p := by unfold edge; nlinarith only [E]
    have H1 := actual_K0_edge_derivative U
    rw [E,F] at H1
    have H2 := (W_first (ell:=0) ⟨P.1.le,P.2⟩ (edge_interior P))
    have W0 : W 0 p=K0 p := by funext t; simp [W]
    rw [W0] at H2
    have C : edgeD (√p)=first p 0 (edge p) := H1.unique H2
    convert ((A.add B).sub ((C1.add C2).const_mul sourceA)).sub
      ((edge_slope_deriv P.1).const_mul ell) using 1
    rw [C]
    simp only [B40,first,zEdge,zPrime,edgeV,Function.comp_apply,zero_sub,sub_zero,div_eq_mul_inv,mul_inv_rev,one_mul]
    ring
  apply H.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds P.1 P.2] with r R
  exact (edgeW_deriv (ell:=ell) R).deriv

end FranklV22YZB19EdgeDerivative
#print axioms FranklV22YZB19EdgeDerivative.edgeW_deriv2

