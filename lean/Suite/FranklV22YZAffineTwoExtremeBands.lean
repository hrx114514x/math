import Suite.FranklV22YZAffineUpperSquare
import Suite.FranklV22YZAffineDiagonalTail
namespace FranklV22YZActualSecondPlane
open Real Set Finset FranklV22YZBreakpoints FranklV22YZEndpointSharpActual FranklV22YZExteriorGram
theorem actual_affine_on_two_extreme_bands (x y : ℝ)
    (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1)
    (hX : x≤0.01 ∨ 0.89≤x) (hY : y≤0.01 ∨ 0.89≤y) :
    D x y≤0.1898*g x*g y+0.1259*Jsharp2 x y := by
  by_cases H : x≤0.01 ∨ 0.9999≤x ∨ y≤0.01 ∨ 0.9999≤y
  · have T := FranklV22YZAffineDiagonalTail.actual_affine_tail x y hx hy H
    simp only [g, pow_two]
    rw [← show g x=√(FranklV22ShiftEntropyConcave.h (x*x)) by simp only [g,pow_two],
        ← show g y=√(FranklV22ShiftEntropyConcave.h (y*y)) by simp only [g,pow_two]]
    rw [← show g x=√(FranklV22ShiftEntropyConcave.h (x*x)) by simp only [g,pow_two],
        ← show g y=√(FranklV22ShiftEntropyConcave.h (y*y)) by simp only [g,pow_two]] at T
    have J := sharp2_nonneg x y hx hy
    have G : 0≤g x*g y := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
    linarith only [T,mul_nonneg (show (0:ℝ)≤0.1898-0.18 by norm_num) G,
      mul_nonneg (show (0:ℝ)≤0.1259 by norm_num) J]
  · push_neg at H
    have X : x∈Icc (0.89:ℝ) 0.9999 :=
      ⟨hX.resolve_left (not_le.mpr H.1),H.2.1.le⟩
    have Y : y∈Icc (0.89:ℝ) 0.9999 :=
      ⟨hY.resolve_left (not_le.mpr H.2.2.1),H.2.2.2.le⟩
    exact FranklV22YZAffineUpperSquare.original_affine_upper_band x y X Y
#print axioms actual_affine_on_two_extreme_bands
end FranklV22YZActualSecondPlane
