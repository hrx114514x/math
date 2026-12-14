import Suite.FranklV22YZExteriorPrices
namespace FranklV22YZExteriorPrices
noncomputable def secondStock (m q ell leak : ℝ) :=
  max 0 ((bN 8 0.9342:ℝ)*(2*q*ell)^3/(1-m^2)^2-(dN 8:ℝ)*(2*q*leak))/8
theorem original_second_mark_lower (m q ql qr ell leak : ℝ)
    (hm : m∈Set.Ico (0.61120:ℝ) 1) (hql : 0≤ql) (hl : ql≤q) (hr : q≤qr)
    (he : 0≤ell) (hv : 0≤leak) :
    max 0 ((secondK:ℝ)*ql^3*ell^3-(secondD:ℝ)*qr*leak) ≤ 0.97*secondStock m q ell leak/(BE:ℝ) := by
  have hm0 : 0≤m := by linarith [hm.1]
  have hm1 : m^2<1 := by nlinarith only [mul_pos (sub_pos.mpr hm.2) (show 0<m+1 by linarith)]
  have hqm : 0≤q := hql.trans hl
  have hqr : 0≤qr := hqm.trans hr
  have hb : 0≤(bN 8 0.9342:ℝ) := by norm_num [bN,hN,Finset.sum_range_succ]
  have hD : 0≤(dN 8:ℝ) := by norm_num [dN,Finset.sum_range_succ]
  have hBE : 0<(BE:ℝ) := by norm_num [BE,sigma,a,gamma]
  have B : (1-m^2)^2 ≤ (1-(0.61120:ℝ)^2)^2 := by
    have S := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.61120) hm.1 2
    exact pow_le_pow_left₀ (sub_nonneg.mpr hm1.le) (by linarith) 2
  have Q : ql^3*ell^3≤q^3*ell^3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hql hl 3) (pow_nonneg he _)
  have Q' := mul_le_mul_of_nonneg_left Q hb
  have H : (bN 8 0.9342:ℝ)*ql^3*ell^3/(1-(0.61120:ℝ)^2)^2 ≤
      (bN 8 0.9342:ℝ)*q^3*ell^3/(1-m^2)^2 := by
    apply (div_le_div_of_nonneg_right (show (bN 8 0.9342:ℝ)*ql^3*ell^3≤(bN 8 0.9342:ℝ)*q^3*ell^3 by
      linarith only [Q']) (by norm_num)).trans
    exact div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hb (pow_nonneg hqm _)) (pow_nonneg he _))
      (sq_pos_of_pos (sub_pos.mpr hm1)) B
  have L : (dN 8:ℝ)*q*leak≤(dN 8:ℝ)*qr*leak :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hD) hv
  have eK : (secondK:ℝ) = 0.97*(bN 8 0.9342:ℝ)/((BE:ℝ)*(1-(0.61120:ℝ)^2)^2) := by
    unfold secondK
    push_cast
    norm_num
  have eD : (secondD:ℝ)=2*0.97*(1/8)*(dN 8:ℝ)/(BE:ℝ) := by
    unfold secondD
    push_cast
    norm_num
  have E (a b : ℝ) : 0.97*(max a b/8)/(BE:ℝ) =
      max (0.97*a/8/(BE:ℝ)) (0.97*b/8/(BE:ℝ)) := by
    rcases le_total a b with R|R
    · rw [max_eq_right R,max_eq_right
        (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left R (by norm_num : (0:ℝ)≤0.97)) (by norm_num)) hBE.le)]
      ring
    · rw [max_eq_left R,max_eq_left
        (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left R (by norm_num : (0:ℝ)≤0.97)) (by norm_num)) hBE.le)]
      ring
  unfold secondStock
  rw [E]
  simp only [mul_zero,zero_div]
  apply max_le_max (le_refl _)
  rw [eK,eD]
  have U := mul_le_mul_of_nonneg_left H (show (0:ℝ)≤0.97/(BE:ℝ) by positivity)
  have V := mul_le_mul_of_nonneg_left L (show (0:ℝ)≤(2*0.97/8)/(BE:ℝ) by positivity)
  have Z : (1-m^2)^2≠0 := (sq_pos_of_pos (sub_pos.mpr hm1)).ne'
  ring_nf at U V ⊢
  linarith only [U,V]
#print axioms original_second_mark_lower
end FranklV22YZExteriorPrices
