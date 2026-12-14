import Suite.FranklV22YZSharpReceiverPolynomials
namespace FranklV22YZSharpAffineNewDual
open Real Set Finset FranklV22YZEndpointGibbs FranklV22YZEndpointSharpActual
open FranklV22YZEndpointCompact FranklV22YZEndpointBB
open scoped BigOperators

def momentCap (a b c d : ℝ) : ℝ :=
  let p:=b*d
  let s:=1-a*c
  max (max (p^2+(1+p)*s^2) (b*d^2+(1-(2-b)*c*(1-d))*s))
      (max (d*b^2+(1-(2-d)*a*(1-b))*s) (p+b^2*(1-c)+(1-a)*d^2+(1-a)^2*(1-c)^2))

private theorem ab_aux (a b c d x y : ℝ)
    (ha : 0≤a) (hb : b≤1) (hc : 0≤c) (hd : d≤1)
    (hx : x∈Icc a b) (hy : y∈Icc c d) :
    x*y^2+(1-(2-x)*y*(1-y))*(1-x*y)≤b*d^2+(1-(2-b)*c*(1-d))*(1-a*c) := by
  have x0 := ha.trans hx.1
  have y0 := hc.trans hy.1
  have x1 := hx.2.trans hb
  have y1 := hy.2.trans hd
  have cs : c≤d := hy.1.trans hy.2
  have dc : 0≤1-d := sub_nonneg.mpr hd
  have f : c*(1-d)≤1/4 := by
    have H := mul_le_mul_of_nonneg_left (sub_le_sub_left cs 1) hc
    nlinarith only [H,sq_nonneg (c-1/2)]
  have r : (2-b)*(c*(1-d))≤1/2 := by
    have B : 0≤b := x0.trans hx.2
    have H := mul_le_mul (show 2-b≤2 by linarith only [B]) f (mul_nonneg hc dc) (by norm_num : (0:ℝ)≤2)
    linarith only [H]
  have R : (1-(2-x)*y*(1-y))*(1-x*y)≤(1-(2-b)*c*(1-d))*(1-a*c) := by
    apply mul_le_mul
    · apply sub_le_sub_left
      have M := mul_le_mul (show 2-b≤2-x by linarith only [hx.2]) hy.1 hc (show 0≤2-x by linarith only [x1])
      exact mul_le_mul M (show 1-d≤1-y by linarith only [hy.2])
        (sub_nonneg.mpr hd) (mul_nonneg (by linarith only [x1]) y0)
    · exact sub_le_sub_left (mul_le_mul hx.1 hy.1 hc x0) 1
    · exact sub_nonneg.mpr (mul_le_one₀ x1 y0 y1)
    · linarith only [r]
  have S : x*y^2≤b*d^2 := mul_le_mul hx.2 (pow_le_pow_left₀ y0 hy.2 2) (sq_nonneg _) (x0.trans hx.2)
  exact add_le_add S R

theorem negMomentPoly_le_cap (a b c d x y : ℝ)
    (ha : 0≤a) (hb : b≤1) (hc : 0≤c) (hd : d≤1)
    (hx : x∈Icc a b) (hy : y∈Icc c d) (t : Choices) :
    negMomentPoly x y t≤momentCap a b c d := by
  have x0 := ha.trans hx.1
  have y0 := hc.trans hy.1
  have x1 := hx.2.trans hb
  have y1 := hy.2.trans hd
  have p0 := mul_nonneg x0 y0
  have p1 := mul_le_one₀ x1 y0 y1
  have pu := mul_le_mul hx.2 hy.2 y0 (x0.trans hx.2)
  have sl := sub_le_sub_left (mul_le_mul hx.1 hy.1 hc x0) 1
  rcases t with ⟨l,r⟩
  cases l <;> cases r
  · have H : x*y+x^2*(1-y)+(1-x)*y^2+(1-x)^2*(1-y)^2≤
        b*d+b^2*(1-c)+(1-a)*d^2+(1-a)^2*(1-c)^2 := by
      have X := sub_nonneg.mpr x1
      have Y := sub_nonneg.mpr y1
      apply add_le_add
      · apply add_le_add
        · exact add_le_add pu (mul_le_mul (pow_le_pow_left₀ x0 hx.2 2) (sub_le_sub_left hy.1 1) Y (sq_nonneg _))
        · exact mul_le_mul (sub_le_sub_left hx.1 1) (pow_le_pow_left₀ y0 hy.2 2) (sq_nonneg _) (X.trans (sub_le_sub_left hx.1 1))
      · exact mul_le_mul (pow_le_pow_left₀ X (sub_le_sub_left hx.1 1) 2)
          (pow_le_pow_left₀ Y (sub_le_sub_left hy.1 1) 2) (sq_nonneg _) (sq_nonneg _)
    exact H.trans ((le_max_right _ _).trans (le_max_right _ _))
  · have H := ab_aux c d a b y x hc hd ha hb hy hx
    rw [mul_comm y x,mul_comm c a] at H
    exact H.trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (ab_aux a b c d x y ha hb hc hd hx hy).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  · have H := add_le_add (pow_le_pow_left₀ p0 pu 2)
      (mul_le_mul (add_le_add_left pu 1) (pow_le_pow_left₀ (sub_nonneg.mpr p1) sl 2)
        (sq_nonneg _) (by linarith only [p0,pu]))
    exact H.trans ((le_max_left _ _).trans (le_max_left _ _))
#print axioms negMomentPoly_le_cap

private theorem round_h_box (a b l r : ℚ) (x : ℝ)
    (ha : 0≤(a:ℝ)) (hb : (b:ℝ)≤1) (hx : x∈Icc (a:ℝ) (b:ℝ))
    (hA : FranklV22ShiftRatEntropy.valid a) (hB : FranklV22ShiftRatEntropy.valid b)
    (hl : l≤FranklV22YZClosedRateCell.hlo a b) (hr : FranklV22YZClosedRateCell.hhi a b≤r) :
    (l:ℝ)≤FranklV22ShiftEntropyConcave.h x ∧ FranklV22ShiftEntropyConcave.h x≤(r:ℝ) := by
  have H := FranklV22YZClosedRateCell.h_cert a b x ha hx.1 hx.2 hb hA hB
  exact ⟨(Rat.cast_le.mpr hl).trans H.1,H.2.trans (Rat.cast_le.mpr hr)⟩

theorem sharp_affine_new_interior_box (x y : ℝ)
    (hx : x∈Icc (0.629:ℝ) 0.631) (hy : y∈Icc (0.309:ℝ) 0.311) :
    FranklV22YZExteriorGram.D x y≤0.1898*FranklV22YZBreakpoints.g x*FranklV22YZBreakpoints.g y+
      0.1259*Jsharp2 x y := by
  have hxi : x∈Ioo (0:ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hyi : y∈Ioo (0:ℝ) 1 := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have J : (0.18:ℝ)≤Jsharp2 x y := by
    have H := polynomial_constant_dual x y 0.82 hxi hyi (fun t =>
      (negMomentPoly_le_cap 0.629 0.631 0.309 0.311 x y
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx hy t).trans (by norm_num [momentCap,max_def]))
    linarith only [H]
  have Hx := round_h_box 0.629 0.631 0.65 0.660 x (by norm_num) (by norm_num)
    (by simpa only [show ((0.629:ℚ):ℝ)=0.629 by norm_num,show ((0.631:ℚ):ℝ)=0.631 by norm_num] using hx)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
  have Hy := round_h_box 0.309 0.311 0.61 0.621 y (by norm_num) (by norm_num)
    (by simpa only [show ((0.309:ℚ):ℝ)=0.309 by norm_num,show ((0.311:ℚ):ℝ)=0.311 by norm_num] using hy)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
  have hxy : x*y∈Icc (0.194:ℝ) 0.197 := by
    exact ⟨(by norm_num : (0.194:ℝ)≤0.629*0.309).trans (mul_le_mul hx.1 hy.1 (by norm_num) hxi.1.le),
      (mul_le_mul hx.2 hy.2 hyi.1.le (by norm_num)).trans (by norm_num)⟩
  have Hz := round_h_box 0.194 0.197 0.491 0.497 (x*y) (by norm_num) (by norm_num)
    (by simpa only [show ((0.194:ℚ):ℝ)=0.194 by norm_num,show ((0.197:ℚ):ℝ)=0.197 by norm_num] using hxy)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
  have Hxx : x^2∈Icc (0.395:ℝ) 0.399 :=
    ⟨(by norm_num : (0.395:ℝ)≤0.629^2).trans (pow_le_pow_left₀ (by norm_num) hx.1 2),
      (pow_le_pow_left₀ hxi.1.le hx.2 2).trans (by norm_num)⟩
  have Hyy : y^2∈Icc (0.095:ℝ) 0.097 :=
    ⟨(by norm_num : (0.095:ℝ)≤0.309^2).trans (pow_le_pow_left₀ (by norm_num) hy.1 2),
      (pow_le_pow_left₀ hyi.1.le hy.2 2).trans (by norm_num)⟩
  have Gx := round_h_box 0.395 0.399 (0.818^2) 0.68 (x^2) (by norm_num) (by norm_num)
    (by simpa only [show ((0.395:ℚ):ℝ)=0.395 by norm_num,show ((0.399:ℚ):ℝ)=0.399 by norm_num] using Hxx)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
  have Gy := round_h_box 0.095 0.097 (0.560^2) 0.32 (y^2) (by norm_num) (by norm_num)
    (by simpa only [show ((0.095:ℚ):ℝ)=0.095 by norm_num,show ((0.097:ℚ):ℝ)=0.097 by norm_num] using Hyy)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide)
  norm_num at Hx Hy Hz Gx Gy
  have gn (z : ℝ) : 0≤FranklV22YZBreakpoints.g z := sqrt_nonneg _
  have Lx : (0.818:ℝ)≤FranklV22YZBreakpoints.g x := by
    unfold FranklV22YZBreakpoints.g
    exact (le_sqrt (by norm_num) (by linarith [Gx.1])).2 (by nlinarith only [Gx.1])
  have Ly : (0.560:ℝ)≤FranklV22YZBreakpoints.g y := by
    unfold FranklV22YZBreakpoints.g
    exact (le_sqrt (by norm_num) (by linarith [Gy.1])).2 (by nlinarith only [Gy.1])
  have A := mul_le_mul hx.2 Hy.2 (by linarith only [Hy.1]) (by norm_num : (0:ℝ)≤0.631)
  have B := mul_le_mul hy.2 Hx.2 (by linarith only [Hx.1]) (by norm_num : (0:ℝ)≤0.311)
  have C := mul_le_mul Lx Ly (by norm_num : (0:ℝ)≤0.560) (gn x)
  unfold FranklV22YZExteriorGram.D
  linarith only [A,B,C,Hz.1,J]
#print axioms sharp_affine_new_interior_box
end FranklV22YZSharpAffineNewDual
