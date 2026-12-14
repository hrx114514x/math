import Suite.FranklV22YZSharpAffineInteriorBox
namespace FranklV22YZSharpAffineNewDual
open Real Set Finset FranklV22YZEndpointGibbs FranklV22YZEndpointSharpActual
open FranklV22YZEndpointCompact FranklV22YZEndpointBB
open scoped BigOperators

open FranklV22ShiftRatLog FranklV22ShiftRatEntropy
def switchUpper (l : ℚ) : ℚ := if l<1/2 then max 0 (upper (costQ l)) else 0
theorem switchUpper_sound (l : ℚ) (u : ℝ) (hl : 0≤l) (hLu : (l:ℝ)≤u)
    (hValid : l<1/2 → validLog (costQ l)) : switchCost u≤(switchUpper l:ℝ) := by
  unfold switchCost switchUpper
  split_ifs with U L L
  · have P := hValid L
    have B := (directed_log _ P.1 P.2).2
    have G : (u^2+3*(1-u)^2)≤(costQ l:ℝ) := by
      unfold costQ
      push_cast
      nlinarith only [mul_nonneg (sub_nonneg.mpr hLu)
        (show 0≤6-4*(u+(l:ℝ)) by linarith only [U,hLu])]
    have H := (log_le_log (by nlinarith only [sq_nonneg u,sq_pos_of_ne_zero (show 1-u≠0 by linarith only [U])] : 0<u^2+3*(1-u)^2) G).trans B
    exact H.trans (Rat.cast_le.mpr (le_max_right _ _))
  · have H : (((1/2:ℚ):ℝ))≤(l:ℝ) := Rat.cast_le.mpr (le_of_not_gt L)
    push_cast at H
    linarith only [U,hLu,H]
  · exact Rat.cast_nonneg.mpr (le_max_left _ _)
  · simp
#print axioms switchUpper_sound

open FranklV22ShiftEntropyConcave FranklV22YZExteriorGram FranklV22YZBreakpoints
open FranklV22YZClosedRateCell FranklV22YZAdaptiveSecondTier

def momentCapQ (a b c d : ℚ) : ℚ :=
  let p:=b*d
  let s:=1-a*c
  max (max (p^2+(1+p)*s^2) (b*d^2+(1-(2-b)*c*(1-d))*s))
      (max (d*b^2+(1-(2-d)*a*(1-b))*s) (p+b^2*(1-c)+(1-a)*d^2+(1-a)^2*(1-c)^2))

theorem cast_momentCapQ (a b c d : ℚ) : (momentCapQ a b c d:ℝ)=momentCap a b c d := by
  simp only [momentCapQ,momentCap,Rat.cast_max]
  push_cast
  rfl

def sharpLowQ (a b c d : ℚ) :=
  max 0 (max (1-momentCapQ a b c d) ((1-d)*hlo a b+(1-b)*hlo c d-switchUpper (a*c)))
def hybridCert (a b c d : ℚ) : Bool :=
  let X := makeCell a b
  let Y := makeCell c d
  decide (X.Valid ∧ Y.Valid ∧ valid (a*c) ∧ valid (b*d) ∧
    0<a ∧ b<1 ∧ 0<c ∧ d<1 ∧ ((a*c<1/2)→validLog (costQ (a*c))) ∧
    min ((b*X.nhi)*(d*Y.nhi)) (b*hhi c d+d*hhi a b-hlo (a*c) (b*d)) ≤ 0.1898*X.glo*Y.glo+ 
      0.1259*(sharpLowQ a b c d))
theorem hybrid_cert_sound (a b c d : ℚ) (C : hybridCert a b c d=true) (x y : ℝ)
    (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ)) :
    D x y≤0.1898*g x*g y+0.1259*Jsharp2 x y := by
  let X := makeCell a b
  let Y := makeCell c d
  obtain ⟨H₁,H₂,Ha,Hb,As,Bs,Cs,Ds,Sv,H₃⟩ := of_decide_eq_true C
  change X.Valid at H₁
  change Y.Valid at H₂
  change min ((b*X.nhi)*(d*Y.nhi)) (b*hhi c d+d*hhi a b-hlo (a*c) (b*d)) ≤ 0.1898*X.glo*Y.glo+0.1259*(sharpLowQ a b c d) at H₃
  obtain ⟨Hhx,Hfx,Hgx,_⟩ := actual_cell_enclosure X H₁ x hx.1 hx.2
  obtain ⟨Hhy,Hfy,Hgy,_⟩ := actual_cell_enclosure Y H₂ y hy.1 hy.2
  rw [f_eq] at Hfx Hfy
  have a0 : 0≤(a:ℝ) := Rat.cast_nonneg.mpr H₁.1
  have b1 : (b:ℝ)≤1 := by exact_mod_cast H₁.2.2.1
  have c0 : 0≤(c:ℝ) := Rat.cast_nonneg.mpr H₂.1
  have d1 : (d:ℝ)≤1 := by exact_mod_cast H₂.2.2.1
  have ghx : 0≤(X.glo:ℝ) := Rat.cast_nonneg.mpr H₁.2.2.2.2.2.2.2.2.2.2.2.1
  have ghy : 0≤(Y.glo:ℝ) := Rat.cast_nonneg.mpr H₂.2.2.2.2.2.2.2.2.2.2.2.1
  have rhx : 0≤h x := by rw [FranklV22ShiftLateScalar.h_eq_bin]; exact binEntropy_nonneg (a0.trans hx.1) (hx.2.trans b1)
  have rhy : 0≤h y := by rw [FranklV22ShiftLateScalar.h_eq_bin]; exact binEntropy_nonneg (c0.trans hy.1) (hy.2.trans d1)
  have Hf := mul_le_mul Hfx.2 Hfy.2 (sqrt_nonneg _) ((sqrt_nonneg _).trans Hfx.2)
  have Hg := mul_le_mul Hgx.1 Hgy.1 ghy (ghx.trans Hgx.1)
  have Hu := (mul_le_mul_of_nonneg_left Hhx.1 (sub_nonneg.mpr d1)).trans
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hy.2 1) rhx)
  have Hv := (mul_le_mul_of_nonneg_left Hhy.1 (sub_nonneg.mpr b1)).trans
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hx.2 1) rhy)
  have HD := (exterior_gram (a0.trans hx.1) (hx.2.trans b1) (c0.trans hy.1) (hy.2.trans d1)).trans Hf
  have HH : ((min ((b*X.nhi)*(d*Y.nhi)) (b*hhi c d+d*hhi a b-hlo (a*c) (b*d)):ℚ):ℝ) ≤
      ((0.1898*X.glo*Y.glo+0.1259*(sharpLowQ a b c d):ℚ):ℝ) := Rat.cast_le.mpr H₃
  have P : X.r=b := rfl
  have Q : Y.r=d := rfl
  have M : X.l=a := rfl
  have N : Y.l=c := rfl
  rw [P,Q] at HD
  change (1-(d:ℝ))*(hlo a b:ℝ)≤(1-y)*h x at Hu
  change (1-(b:ℝ))*(hlo c d:ℝ)≤(1-x)*h y at Hv
  have XY := h_cert (a*c) (b*d) (x*y) (by push_cast; positivity)
    (by push_cast; exact mul_le_mul hx.1 hy.1 c0 (a0.trans hx.1))
    (by push_cast; exact mul_le_mul hx.2 hy.2 (c0.trans hy.1) (a0.trans (hx.1.trans hx.2)))
    (by push_cast; exact mul_le_one₀ b1 (c0.trans (hy.1.trans hy.2)) d1) Ha Hb
  have Sx : h x≤(hhi a b:ℝ) := Hhx.2
  have Sy : h y≤(hhi c d:ℝ) := Hhy.2
  have Gx := mul_le_mul hx.2 Sy rhy (a0.trans (hx.1.trans hx.2))
  have Gy := mul_le_mul hy.2 Sx rhx (c0.trans (hy.1.trans hy.2))
  have D' : D x y≤(((b*hhi c d+d*hhi a b-hlo (a*c) (b*d)):ℚ):ℝ) := by
    push_cast at XY ⊢
    unfold D
    linarith only [Gx,Gy,XY.1]
  rw [Rat.cast_min] at HH
  push_cast at HD D' HH
  have W := (le_min HD D').trans HH
  push_cast at W
  have OX : x∈Ioo (0:ℝ) 1 := ⟨(Rat.cast_pos.mpr As).trans_le hx.1,hx.2.trans_lt (by exact_mod_cast Bs)⟩
  have OY : y∈Ioo (0:ℝ) 1 := ⟨(Rat.cast_pos.mpr Cs).trans_le hy.1,hy.2.trans_lt (by exact_mod_cast Ds)⟩
  have SP := switchUpper_sound (a*c) (x*y) (by exact_mod_cast mul_nonneg a0 c0)
    (by push_cast; exact mul_le_mul hx.1 hy.1 c0 (a0.trans hx.1)) Sv
  have BA := sharp2_dominates_literal_BB x y OX OY
  have BB : ((1-(d:ℝ))*(hlo a b:ℝ)+(1-(b:ℝ))*(hlo c d:ℝ)-(switchUpper (a*c):ℝ))≤Jsharp2 x y := by
    refine le_trans ?_ ((le_max_right 0 (V x y-switchCost (x*y))).trans BA)
    unfold V
    linarith only [SP,Hu,Hv]
  have PO := polynomial_constant_dual x y (momentCap a b c d) OX OY
    (fun t=>negMomentPoly_le_cap a b c d x y a0 b1 c0 d1 hx hy t)
  have HQ : (sharpLowQ a b c d:ℝ)≤Jsharp2 x y := by
    unfold sharpLowQ
    simp only [Rat.cast_max,Rat.cast_zero]
    push_cast
    rw [cast_momentCapQ]
    exact max_le (sharp2_nonneg x y ⟨OX.1.le,OX.2.le⟩ ⟨OY.1.le,OY.2.le⟩) (max_le PO BB)
  linarith only [W,Hg,HQ]
#print axioms hybrid_cert_sound
def hybridCheck : Nat→ℚ→ℚ→ℚ→ℚ→Bool
  | 0,a,b,c,d => hybridCert a b c d
  | n+1,a,b,c,d =>
    if hybridCert a b c d then true else
    if d-c≤b-a then hybridCheck n a ((a+b)/2) c d && hybridCheck n ((a+b)/2) b c d
    else hybridCheck n a b c ((c+d)/2) && hybridCheck n a b ((c+d)/2) d
theorem hybrid_check_sound (n : Nat) (a b c d : ℚ) (C : hybridCheck n a b c d=true) (x y : ℝ)
    (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ)) :
    D x y≤0.1898*g x*g y+0.1259*Jsharp2 x y := by
  induction n generalizing a b c d with
  | zero => exact hybrid_cert_sound a b c d C x y hx hy
  | succ n ih =>
    rw [hybridCheck] at C
    split at C
    · rename_i C'
      exact hybrid_cert_sound a b c d C' x y hx hy
    · split at C
      · rw [Bool.and_eq_true] at C
        by_cases X : x≤(((a+b)/2:ℚ):ℝ)
        · exact ih _ _ _ _ C.1 ⟨hx.1,X⟩ hy
        · exact ih _ _ _ _ C.2 ⟨(le_of_not_ge X),hx.2⟩ hy
      · rw [Bool.and_eq_true] at C
        by_cases Y : y≤(((c+d)/2:ℚ):ℝ)
        · exact ih _ _ _ _ C.1 hx ⟨hy.1,Y⟩
        · exact ih _ _ _ _ C.2 hx ⟨(le_of_not_ge Y),hy.2⟩

#print axioms hybrid_check_sound

set_option maxHeartbeats 0 in
theorem checked_broad_sharp_box : hybridCheck 14 0.50 0.70 0.20 0.50=true := by native_decide
theorem actual_affine_broad_sharp_box (x y : ℝ)
    (hx : x∈Icc (0.50:ℝ) 0.70) (hy : y∈Icc (0.20:ℝ) 0.50) :
    D x y≤0.1898*g x*g y+0.1259*Jsharp2 x y :=
  hybrid_check_sound 14 0.50 0.70 0.20 0.50 checked_broad_sharp_box x y
    (by push_cast; exact hx) (by push_cast; exact hy)
#print axioms actual_affine_broad_sharp_box
end FranklV22YZSharpAffineNewDual
