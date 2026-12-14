import Suite.FranklV22YZSharpAffineHybridMiddle
import Suite.FranklV22YZAffineDiagonalTail
namespace FranklV22YZSharpAffineNewDual
open Real Set Finset FranklV22YZEndpointSharpActual FranklV22YZEndpointCompact
open FranklV22ShiftEntropyConcave FranklV22YZExteriorGram FranklV22YZBreakpoints
open FranklV22YZClosedRateCell FranklV22YZAdaptiveSecondTier

theorem momentCapQ_flip (a b c d : ℚ) : momentCapQ a b c d=momentCapQ c d a b := by
  unfold momentCapQ
  simp only [mul_comm d b,mul_comm c a]
  have H : b*d+b^2*(1-c)+(1-a)*d^2+(1-a)^2*(1-c)^2 =
      b*d+d^2*(1-a)+(1-c)*b^2+(1-c)^2*(1-a)^2 := by ring
  rw [←H]
  simp only [mul_comm (1-(2-b)*c*(1-d)) (1-a*c),mul_comm (1-(2-d)*a*(1-b)) (1-a*c)]
  ac_rfl

theorem sharpLowQ_flip (a b c d : ℚ) : sharpLowQ a b c d=sharpLowQ c d a b := by
  unfold sharpLowQ
  rw [momentCapQ_flip c d a b,mul_comm c a,add_comm ((1-b)*hlo c d) ((1-d)*hlo a b)]

theorem hybridCert_flip (a b c d : ℚ) : hybridCert a b c d=hybridCert c d a b := by
  unfold hybridCert
  dsimp only
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [sharpLowQ_flip c d a b]
  rw [mul_comm c a,mul_comm d b]
  rw [mul_comm (d*(makeCell c d).nhi) (b*(makeCell a b).nhi)]
  rw [add_comm (d*hhi a b) (b*hhi c d)]
  have Z : (0.1898:ℚ)*(makeCell c d).glo*(makeCell a b).glo =
      0.1898*(makeCell a b).glo*(makeCell c d).glo := by ring
  rw [Z]
  simp only [and_assoc,and_comm,and_left_comm]
#print axioms hybridCert_flip

theorem hybrid_check_sound_flip (n : Nat) (a b c d : ℚ) (C : hybridCheck n a b c d=true) (x y : ℝ)
    (hx : x∈Icc (c:ℝ) (d:ℝ)) (hy : y∈Icc (a:ℝ) (b:ℝ)) :
    D x y≤0.1898*g x*g y+0.1259*Jsharp2 x y := by
  have CS (a b c d : ℚ) (A : hybridCert a b c d=true)
      (H : x∈Icc (c:ℝ) (d:ℝ)) (J : y∈Icc (a:ℝ) (b:ℝ)) :
      D x y≤0.1898*g x*g y+0.1259*Jsharp2 x y :=
    hybrid_cert_sound c d a b (hybridCert_flip c d a b ▸ A) x y H J
  induction n generalizing a b c d with
  | zero => exact CS a b c d C hx hy
  | succ n ih =>
    rw [hybridCheck] at C
    split at C
    · rename_i C'
      exact CS a b c d C' hx hy
    · split at C
      · rw [Bool.and_eq_true] at C
        by_cases Y : y≤(((a+b)/2:ℚ):ℝ)
        · exact ih _ _ _ _ C.1 hx ⟨hy.1,Y⟩
        · exact ih _ _ _ _ C.2 hx ⟨(le_of_not_ge Y),hy.2⟩
      · rw [Bool.and_eq_true] at C
        by_cases X : x≤(((c+d)/2:ℚ):ℝ)
        · exact ih _ _ _ _ C.1 ⟨hx.1,X⟩ hy
        · exact ih _ _ _ _ C.2 ⟨(le_of_not_ge X),hx.2⟩ hy
#print axioms hybrid_check_sound_flip
end FranklV22YZSharpAffineNewDual

namespace FranklV22YZSharpAffineNewDual
open Real Set FranklV22YZBreakpoints FranklV22YZEndpointSharpActual FranklV22YZExteriorGram

theorem original_affine_of_low_and_high
    (low : hybridCheck 26 0.01 0.71 0.01 0.9999=true)
    (high : ∀ x y : ℝ, x∈Icc (0.71:ℝ) 0.9999 → y∈Icc (0.71:ℝ) 0.9999 →
      D x y≤0.1898*g x*g y+0.1259*Jsharp2 x y)
    (x y : ℝ) (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) :
    D x y≤0.1898*g x*g y+0.1259*Jsharp2 x y := by
  by_cases H : x≤0.01 ∨ 0.9999≤x ∨ y≤0.01 ∨ 0.9999≤y
  · have T := FranklV22YZAffineDiagonalTail.actual_affine_tail x y hx hy H
    rw [← show g x=√(FranklV22ShiftEntropyConcave.h (x*x)) by simp only [g,pow_two],
        ← show g y=√(FranklV22ShiftEntropyConcave.h (y*y)) by simp only [g,pow_two]] at T
    have J := sharp2_nonneg x y hx hy
    have G : 0≤g x*g y := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
    linarith only [T,mul_nonneg (show (0:ℝ)≤0.1898-0.18 by norm_num) G,
      mul_nonneg (show (0:ℝ)≤0.1259 by norm_num) J]
  · push_neg at H
    have X : x∈Icc (0.01:ℝ) 0.9999 := ⟨H.1.le,H.2.1.le⟩
    have Y : y∈Icc (0.01:ℝ) 0.9999 := ⟨H.2.2.1.le,H.2.2.2.le⟩
    by_cases hX : x≤0.71
    · exact hybrid_check_sound 26 0.01 0.71 0.01 0.9999 low x y
        (by push_cast; exact ⟨X.1,hX⟩) (by push_cast; exact Y)
    · by_cases hY : y≤0.71
      · exact hybrid_check_sound_flip 26 0.01 0.71 0.01 0.9999 low x y
          (by push_cast; exact X) (by push_cast; exact ⟨Y.1,hY⟩)
      · exact high x y ⟨(lt_of_not_ge hX).le,X.2⟩ ⟨(lt_of_not_ge hY).le,Y.2⟩
#print axioms original_affine_of_low_and_high
end FranklV22YZSharpAffineNewDual
