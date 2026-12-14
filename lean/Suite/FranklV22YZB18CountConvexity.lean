import Suite.FranklV22YZB18LiteralIdentity
import Suite.FranklV22YZB18SlopePrice

namespace FranklV22YZB18CountConvexity
open Real Set FranklV10MaskedCurvature
open FranklV22YZEarlyRawTransfer (sourceA)
open FranklV22YZB18LiteralIdentity (K0 W)
open FranklV22YZB18SlopePrice (Da)

noncomputable def pt (p a t : ℝ) := p+a*t
noncomputable def vv (p t : ℝ) := t/(1-p)
noncomputable def first (p ell t : ℝ) :=
    0.03*(1/4)*entropySlope (pt p (1/4) t)+0.97*(1/8)*entropySlope (pt p (1/8) t)-
      sourceA*entropySlope (vv p t)-ell
noncomputable def second (p t : ℝ) :=
  sourceA/((1-p)*(vv p t)*(1-vv p t))-
    0.03*(1/4)^2/(pt p (1/4) t*(1-pt p (1/4) t))-
    0.97*(1/8)^2/(pt p (1/8) t*(1-pt p (1/8) t))

theorem pt_legal {p a t : ℝ} (P : p∈Ico (0:ℝ) 1) (A : a∈Ioo (0:ℝ) 1)
    (T : t∈Ioo (0:ℝ) (1-p)) : pt p a t∈Ioo (0:ℝ) 1 := by
  unfold pt
  have L := mul_pos A.1 T.1
  have U := (mul_lt_of_lt_one_left T.1 A.2).trans T.2
  exact ⟨by linarith [P.1],by linarith⟩

theorem vv_legal {p t : ℝ} (P : p∈Ico (0:ℝ) 1)
    (T : t∈Ioo (0:ℝ) (1-p)) : vv p t∈Ioo (0:ℝ) 1 := by
  have H := sub_pos.mpr P.2
  exact ⟨div_pos T.1 H,(div_lt_one H).mpr T.2⟩

theorem W_first {p t ell : ℝ} (P : p∈Ico (0:ℝ) 1) (T : t∈Ioo (0:ℝ) (1-p)) :
    HasDerivAt (W ell p) (first p ell t) t := by
  have p4 := pt_legal P (show (1/4:ℝ)∈Ioo 0 1 by norm_num) T
  have p8 := pt_legal P (show (1/8:ℝ)∈Ioo 0 1 by norm_num) T
  have X := (bitEntropy_deriv p4.1 p4.2).comp t (((hasDerivAt_id t).const_mul (1/4:ℝ)).const_add p)
  have Y := (bitEntropy_deriv p8.1 p8.2).comp t (((hasDerivAt_id t).const_mul (1/8:ℝ)).const_add p)
  have V := vv_legal P T
  have Z := (bitEntropy_deriv V.1 V.2).comp t ((hasDerivAt_id t).div_const (1-p))
  convert (((X.const_mul (0.03:ℝ)).add (Y.const_mul (0.97:ℝ))).sub
    ((Z.const_mul (1-p)).const_mul sourceA)).sub ((hasDerivAt_id t).const_mul ell) using 1
  simp only [first,Function.comp_def,id_eq,mul_one]
  field_simp [(sub_pos.mpr P.2).ne'] <;> ring

theorem W_second {p t ell : ℝ} (P : p∈Ico (0:ℝ) 1) (T : t∈Ioo (0:ℝ) (1-p)) :
    HasDerivAt (deriv (W ell p)) (second p t) t := by
  have p4 := pt_legal P (show (1/4:ℝ)∈Ioo 0 1 by norm_num) T
  have p8 := pt_legal P (show (1/8:ℝ)∈Ioo 0 1 by norm_num) T
  have X := (entropySlope_deriv p4.1 p4.2).comp t (((hasDerivAt_id t).const_mul (1/4:ℝ)).const_add p)
  have Y := (entropySlope_deriv p8.1 p8.2).comp t (((hasDerivAt_id t).const_mul (1/8:ℝ)).const_add p)
  have V := vv_legal P T
  have Z := (entropySlope_deriv V.1 V.2).comp t ((hasDerivAt_id t).div_const (1-p))
  have D : HasDerivAt (first p ell) (second p t) t := by
    convert (((X.const_mul ((0.03:ℝ)*(1/4))).add (Y.const_mul ((0.97:ℝ)*(1/8)))).sub
      (Z.const_mul sourceA)).sub_const ell using 1
    simp only [second,Function.comp_def,id_eq,mul_one]
    simp only [div_eq_mul_inv,mul_inv_rev,one_mul]
    ring
  apply D.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds T.1 T.2] with s S
  exact (W_first (ell:=ell) P S).deriv

theorem single_channel_curvature {p t a : ℝ} (P : p∈Ico (0:ℝ) 1)
    (T : t∈Ioo (0:ℝ) (1-p)) (A : a∈Ioo (0:ℝ) 1) :
    a^2/(pt p a t*(1-pt p a t)) ≤ a/((1-p)*vv p t*(1-vv p t)) := by
  have V := vv_legal P T
  have Q := pt_legal P A T
  have E : (1-p)*vv p t=t := by
    unfold vv
    field_simp [(sub_pos.mpr P.2).ne']
  have H1 : a*vv p t ≤ pt p a t := by
    unfold pt
    rw [show p+a*t = p+a*((1-p)*vv p t) by rw [E]]
    nlinarith only [mul_nonneg P.1 (sub_nonneg.mpr
      ((mul_le_of_le_one_right A.1.le V.2.le).trans A.2.le))]
  have H2 : (1-p)*(1-vv p t)≤1-pt p a t := by
    unfold pt
    rw [show p+a*t = p+a*((1-p)*vv p t) by rw [E]]
    nlinarith only [mul_nonneg (sub_nonneg.mpr A.2.le) (mul_nonneg (sub_nonneg.mpr P.2.le) V.1.le)]
  have R := mul_le_mul H1 H2 (mul_nonneg (sub_nonneg.mpr P.2.le) (sub_nonneg.mpr V.2.le)) Q.1.le
  have A' : a*((1-p)*vv p t*(1-vv p t)) ≤ pt p a t*(1-pt p a t) := by
    nlinarith only [R]
  apply (div_le_div_iff₀ (mul_pos Q.1 (sub_pos.mpr Q.2))
    (mul_pos (mul_pos (sub_pos.mpr P.2) V.1) (sub_pos.mpr V.2))).mpr
  nlinarith only [mul_le_mul_of_nonneg_left A' A.1.le]

/-- Actual B.19(a), on the whole open coarsened count interval. -/
theorem original_W_count_curvature {p t ell : ℝ} (P : p∈Ico (0:ℝ) 1) (T : t∈Ioo (0:ℝ) (1-p)) :
    4*Da/(1-p) ≤ Da/((1-p)*vv p t*(1-vv p t)) ∧
      Da/((1-p)*vv p t*(1-vv p t)) ≤ deriv^[2] (W ell p) t := by
  have V := vv_legal P T
  have H := sub_pos.mpr P.2
  have B := mul_pos (mul_pos H V.1) (sub_pos.mpr V.2)
  have D0 : 0≤Da := sub_nonneg.mpr FranklV22YZLateS30RawAccount.sourceA_above_weighted_trigger
  constructor
  · apply (div_le_div_iff₀ H B).mpr
    have NN : 4*(vv p t*(1-vv p t))≤1 := by nlinarith only [sq_nonneg (vv p t-(1/2:ℝ))]
    have X := mul_le_mul_of_nonneg_left NN (mul_nonneg D0 H.le)
    nlinarith only [X]
  · rw [show deriv^[2] (W ell p) t = deriv (deriv (W ell p)) t from rfl,(W_second P T).deriv]
    unfold second Da
    have C4 := single_channel_curvature P T (show (1/4:ℝ)∈Ioo 0 1 by norm_num)
    have C8 := single_channel_curvature P T (show (1/8:ℝ)∈Ioo 0 1 by norm_num)
    rw [sub_div]
    have E : (0.12875:ℝ)/((1-p)*vv p t*(1-vv p t)) =
      0.03*((1/4)/((1-p)*vv p t*(1-vv p t)))+0.97*((1/8)/((1-p)*vv p t*(1-vv p t))) := by ring
    rw [E]
    rw [mul_div_assoc,mul_div_assoc]
    linarith only [C4,C8]

end FranklV22YZB18CountConvexity
#print axioms FranklV22YZB18CountConvexity.original_W_count_curvature

