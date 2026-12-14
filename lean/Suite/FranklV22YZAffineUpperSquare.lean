import Suite.FranklV22YZAdaptiveSecondTier
import Suite.FranklV22YZEndpointSharpActual
namespace FranklV22YZAffineUpperSquare
open Real Set FranklV22ShiftEntropyConcave FranklV22YZExteriorGram
open FranklV22YZBreakpoints FranklV22YZClosedRateCell FranklV22YZAdaptiveSecondTier
open FranklV22YZEndpointCompact FranklV22YZEndpointSharpActual FranklV22ShiftRatEntropy

def cert (a b c d : ℚ) : Bool :=
  let X := makeCell a b
  let Y := makeCell c d
  decide (X.Valid ∧ Y.Valid ∧ valid (a*c) ∧ valid (b*d) ∧
    min ((b*X.nhi)*(d*Y.nhi)) (b*hhi c d+d*hhi a b-hlo (a*c) (b*d)) ≤ 0.1898*X.glo*Y.glo+
      0.1259*((1-d)*hlo a b+(1-b)*hlo c d))
theorem cert_sound (a b c d : ℚ) (C : cert a b c d=true) (x y : ℝ)
    (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ)) :
    D x y≤0.1898*g x*g y+0.1259*V x y := by
  let X := makeCell a b
  let Y := makeCell c d
  obtain ⟨H₁,H₂,Ha,Hb,H₃⟩ := of_decide_eq_true C
  change X.Valid at H₁
  change Y.Valid at H₂
  change min ((b*X.nhi)*(d*Y.nhi)) (b*hhi c d+d*hhi a b-hlo (a*c) (b*d)) ≤ 0.1898*X.glo*Y.glo+0.1259*((1-d)*hlo a b+(1-b)*hlo c d) at H₃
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
      ((0.1898*X.glo*Y.glo+0.1259*((1-d)*hlo a b+(1-b)*hlo c d):ℚ):ℝ) := Rat.cast_le.mpr H₃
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
  unfold V
  linarith only [W,Hg,Hu,Hv]
def check : Nat→ℚ→ℚ→ℚ→ℚ→Bool
  | 0,a,b,c,d => cert a b c d
  | n+1,a,b,c,d =>
    if cert a b c d then true else
    if d-c≤b-a then check n a ((a+b)/2) c d && check n ((a+b)/2) b c d
    else check n a b c ((c+d)/2) && check n a b ((c+d)/2) d
theorem check_sound (n : Nat) (a b c d : ℚ) (C : check n a b c d=true) (x y : ℝ)
    (hx : x∈Icc (a:ℝ) (b:ℝ)) (hy : y∈Icc (c:ℝ) (d:ℝ)) :
    D x y≤0.1898*g x*g y+0.1259*V x y := by
  induction n generalizing a b c d with
  | zero => exact cert_sound a b c d C x y hx hy
  | succ n ih =>
    rw [check] at C
    split at C
    · rename_i C'
      exact cert_sound a b c d C' x y hx hy
    · split at C
      · rw [Bool.and_eq_true] at C
        by_cases X : x≤(((a+b)/2:ℚ):ℝ)
        · exact ih _ _ _ _ C.1 ⟨hx.1,X⟩ hy
        · exact ih _ _ _ _ C.2 ⟨(le_of_not_ge X),hx.2⟩ hy
      · rw [Bool.and_eq_true] at C
        by_cases Y : y≤(((c+d)/2:ℚ):ℝ)
        · exact ih _ _ _ _ C.1 hx ⟨hy.1,Y⟩
        · exact ih _ _ _ _ C.2 hx ⟨(le_of_not_ge Y),hy.2⟩
set_option maxHeartbeats 0 in
theorem checked_upper : check 22 0.89 0.9999 0.89 0.9999=true := by native_decide
theorem original_affine_upper_band (x y : ℝ) (hx : x∈Icc (0.89:ℝ) 0.9999) (hy : y∈Icc (0.89:ℝ) 0.9999) :
    D x y≤0.1898*g x*g y+0.1259*Jsharp2 x y := by
  have A := check_sound 22 0.89 0.9999 0.89 0.9999 checked_upper x y
    (by push_cast; exact hx) (by push_cast; exact hy)
  have T := sharp2_dominates_literal_BB x y ⟨by linarith [hx.1],by linarith [hx.2]⟩
    ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have P : ¬ x*y<1/2 := by
    have H := mul_le_mul hx.1 hy.1 (by norm_num : (0:ℝ)≤0.89) (by linarith [hx.1] : 0≤x)
    linarith
  rw [switchCost,if_neg P,sub_zero] at T
  have B := (le_max_right 0 (V x y)).trans T
  linarith only [A,mul_le_mul_of_nonneg_left B (by norm_num : (0:ℝ)≤0.1259)]
#print axioms original_affine_upper_band
end FranklV22YZAffineUpperSquare
