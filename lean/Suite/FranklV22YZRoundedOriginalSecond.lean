import Suite.FranklV22YZExteriorOriginalMarkStock
namespace FranklV22YZExteriorPrices
open Real Set
theorem rounded_original_second_local (m e D P J F j q ql qr ell leak : ℝ)
    (hm : m∈Ico (0.61120:ℝ) 1) (he : 0.09≤e) (hD : D≤F) (hF : 0≤F) (hP : 0≤P)
    (hAffine : (D-0.1898*P)/0.1259≤J) (hQuad : 2*j^2≤J)
    (hql : 0≤ql) (hl : ql≤q) (hr : q≤qr) (hell : 0≤ell) (hleak : 0≤leak) :
    0.21496164*P-F+0.20308538*(m-0.61120)+
      max 0 (0.02162026*P-0.1139108*F+0.02868273*j^2)+
      max 0 (0.15135016*ql^3*ell^3-0.10922534*qr*leak)
    ≤ (2*(9.55+(sigma:ℝ)+(a:ℝ))*(m-0.61120)*e+
      9.55*(gamma:ℝ)*P-(9.55+(sigma:ℝ))*D+(a:ℝ)*J+0.97*secondStock m q ell leak)/(BE:ℝ) := by
  obtain ⟨r0,g0,t0,k0,d0,dd0,j0⟩ := second_tier_rounded_parameters
  have r : (0.21496164:ℝ)≤((GE/BE:ℚ):ℝ) := by
    have H : ((0.21496164:ℚ):ℝ)≤((GE/BE:ℚ):ℝ) := Rat.cast_le.mpr r0
    convert H using 1 <;> norm_num
  have g : (0.02162026:ℝ)≤0.1898*(deltaD:ℝ) := by
    have H : ((0.02162026:ℚ):ℝ)≤((0.1898*deltaD:ℚ):ℝ) := Rat.cast_le.mpr g0
    push_cast at H
    convert H using 1 <;> norm_num
  have t : (0.20308538:ℝ)≤(tau:ℝ) := by
    have H : ((0.20308538:ℚ):ℝ)≤(tau:ℝ) := Rat.cast_le.mpr t0
    convert H using 1 <;> norm_num
  have k : (0.15135016:ℝ)≤(secondK:ℝ) := by
    have H : ((0.15135016:ℚ):ℝ)≤(secondK:ℝ) := Rat.cast_le.mpr k0
    convert H using 1 <;> norm_num
  have d : (secondD:ℝ)≤0.10922534 := by
    have H : (secondD:ℝ)≤((0.10922534:ℚ):ℝ) := Rat.cast_le.mpr d0
    convert H using 1 <;> norm_num
  have dd : (deltaD:ℝ)≤0.1139108 := by
    have H : (deltaD:ℝ)≤((0.1139108:ℚ):ℝ) := Rat.cast_le.mpr dd0
    convert H using 1 <;> norm_num
  have jj : (0.02868273:ℝ)≤(deltaJ:ℝ) := by
    have H : ((0.02868273:ℚ):ℝ)≤(deltaJ:ℝ) := Rat.cast_le.mpr j0
    convert H using 1 <;> norm_num
  have G := (original_second_mark_lower m q ql qr ell leak hm hql hl hr hell hleak)
  have B := B7_from_literal_supports m e D P J F j _ _ hm.1 he hD hAffine hQuad G
  apply le_trans _ B
  have R := mul_le_mul_of_nonneg_right r hP
  have T := mul_le_mul_of_nonneg_right t (sub_nonneg.mpr hm.1)
  have Dd := mul_le_mul_of_nonneg_right dd hF
  have Gg := mul_le_mul_of_nonneg_right g hP
  have Jj := mul_le_mul_of_nonneg_right jj (sq_nonneg j)
  have Qr := hql.trans (hl.trans hr)
  have Kk := mul_le_mul_of_nonneg_right k (mul_nonneg (pow_nonneg hql 3) (pow_nonneg hell 3))
  have Dd' := mul_le_mul_of_nonneg_right d (mul_nonneg Qr hleak)
  have M : max 0 (0.15135016*ql^3*ell^3-0.10922534*qr*leak)
    ≤ max 0 ((secondK:ℝ)*ql^3*ell^3-(secondD:ℝ)*qr*leak) :=
    max_le_max le_rfl (by nlinarith only [Kk,Dd'])
  have E : max 0 (0.02162026*P-0.1139108*F+0.02868273*j^2)≤
      max 0 (0.1898*(deltaD:ℝ)*P-(deltaD:ℝ)*F+(deltaJ:ℝ)*j^2) :=
    max_le_max le_rfl (by linarith only [Gg,Dd,Jj])
  linarith only [R,T,M,E]
#print axioms rounded_original_second_local
end FranklV22YZExteriorPrices
