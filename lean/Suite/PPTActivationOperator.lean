import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped BigOperators ComplexConjugate InnerProductSpace
namespace PPTActivationOperator
noncomputable section

variable {I H : Type*} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

abbrev Op (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] := H →L[ℂ] H

def mean (p : I → ℝ) (Q : I → Op H) : Op H := ∑ i, (p i:ℂ) • Q i

def sandwich (p : I → ℝ) (Q : I → Op H) (W : Op H) : Op H :=
  ∑ i, (p i:ℂ) • (Q i * W * Q i)

/-- Energy identity for one vector followed by the operator norm bound. -/
private theorem weighted_energy (p : I → ℝ) (Q : I → Op H)
    (hQ : ∀ i, (Q i).adjoint = Q i) (hQQ : ∀ i, Q i * Q i = Q i) (x : H) :
    (∑ i, p i * ‖Q i x‖^2) ≤ ‖mean p Q‖ * ‖x‖^2 := by
  have hi (i : I) : @inner ℂ _ _ x (Q i x) = @inner ℂ _ _ (Q i x) (Q i x) := by
    have hmul : Q i (Q i x) = Q i x := by
      simpa only [ContinuousLinearMap.mul_apply] using
        congrArg (fun F : Op H => F x) (hQQ i)
    calc
      _ = @inner ℂ _ _ x ((Q i).adjoint (Q i x)) := by rw [hQ, hmul]
      _ = _ := ContinuousLinearMap.adjoint_inner_right _ _ _
  have hre (i : I) : (@inner ℂ _ _ (Q i x) (Q i x)).re = ‖Q i x‖^2 :=
    (norm_sq_eq_re_inner (𝕜:=ℂ) (Q i x)).symm
  have hinner : (@inner ℂ _ _ x (mean p Q x)).re = ∑ i, p i * ‖Q i x‖^2 := by
    simp only [mean, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      inner_sum, inner_smul_right, hi, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hre]
  rw [← hinner]
  calc
    _ ≤ ‖@inner ℂ _ _ x (mean p Q x)‖ := Complex.re_le_norm _
    _ ≤ ‖x‖ * ‖mean p Q x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖mean p Q‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left ((mean p Q).le_opNorm x) (norm_nonneg _)
    _ = _ := by ring

private theorem weighted_CS (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (x y : I → ℝ) :
    (∑ i, p i * x i * y i)^2 ≤ (∑ i, p i * x i^2) * ∑ i, p i * y i^2 :=
  Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul Finset.univ
    (fun i _ => mul_nonneg (hp i) (sq_nonneg _))
    (fun i _ => mul_nonneg (hp i) (sq_nonneg _))
    (fun i _ => by ring)

/-- Actual norm estimate for the noncommuting, weighted projection sandwich.
No simultaneous diagonalization or commutation between projections required. -/
theorem sandwich_norm (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (Q : I → Op H) (hQ : ∀ i, (Q i).adjoint = Q i)
    (hQQ : ∀ i, Q i * Q i = Q i) (W : Op H) :
    ‖sandwich p Q W‖ ≤ ‖mean p Q‖ * ‖W‖ := by
  let S := sandwich p Q W
  let M := mean p Q
  have hsum (x y : H) :
      (∑ i, p i * ‖Q i y‖ * ‖Q i x‖) ≤ ‖M‖ * ‖y‖ * ‖x‖ := by
    have hCS := weighted_CS p hp (fun i => ‖Q i y‖) (fun i => ‖Q i x‖)
    have h1 := weighted_energy p Q hQ hQQ y
    have h2 := weighted_energy p Q hQ hQQ x
    have hmul := mul_le_mul h1 h2
      (Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (sq_nonneg _)))
      (mul_nonneg (norm_nonneg _) (sq_nonneg _))
    have hmul' : (∑ i, p i * ‖Q i y‖ * ‖Q i x‖)^2 ≤ (‖M‖ * ‖y‖ * ‖x‖)^2 :=
      hCS.trans (hmul.trans_eq (by dsimp [M]; ring))
    exact (sq_le_sq₀ (Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hp i) (norm_nonneg _))
      (norm_nonneg _)) (by positivity)).mp hmul'
  have hin (x y : H) : ‖@inner ℂ _ _ y (S x)‖ ≤ ‖M‖ * ‖W‖ * ‖x‖ * ‖y‖ := by
    have hexp : @inner ℂ _ _ y (S x) = ∑ i, (p i:ℂ) * @inner ℂ _ _ (Q i y) (W (Q i x)) := by
      simp only [S, sandwich, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.mul_apply, inner_sum, inner_smul_right]
      apply Finset.sum_congr rfl; intro i _
      congr 1
      calc
        @inner ℂ _ _ y (Q i (W (Q i x))) =
            @inner ℂ _ _ y ((Q i).adjoint (W (Q i x))) := by rw [hQ]
        _ = _ := ContinuousLinearMap.adjoint_inner_right (Q i) y _
    rw [hexp]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i, ‖W‖ * (p i * ‖Q i y‖ * ‖Q i x‖) := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp i)]
        calc
          _ ≤ p i * (‖Q i y‖ * ‖W (Q i x)‖) :=
            mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (hp i)
          _ ≤ p i * (‖Q i y‖ * (‖W‖ * ‖Q i x‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (W.le_opNorm _) (norm_nonneg _)) (hp i)
          _ = _ := by ring
      _ ≤ ‖W‖ * (‖M‖ * ‖y‖ * ‖x‖) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hsum x y) (norm_nonneg _)
      _ = _ := by ring
  change ‖S‖ ≤ ‖M‖ * ‖W‖
  refine S.opNorm_le_bound (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun x => ?_)
  by_cases h : S x = 0
  · rw [h,norm_zero]; positivity
  · have hs := hin x (S x)
    have hnorm : ‖@inner ℂ _ _ (S x) (S x)‖ = ‖S x‖^2 :=
      (inner_self_re_eq_norm (𝕜:=ℂ) (S x)).symm.trans (norm_sq_eq_re_inner (𝕜:=ℂ) (S x)).symm
    rw [hnorm, pow_two] at hs
    exact le_of_mul_le_mul_right hs (norm_pos_iff.mpr h)

#print axioms sandwich_norm
end
end PPTActivationOperator
