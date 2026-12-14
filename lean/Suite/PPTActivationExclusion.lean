import Suite.PPTActivationPerturbation

open scoped InnerProductSpace BigOperators
namespace PPTActivationExclusion
noncomputable section

open PPTActivationOperator PPTActivationPerturbation
variable {I H : Type*} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

def Pos (W : Op H) : Prop :=
  W.adjoint = W ∧ ∀ x, 0 ≤ (@inner ℂ _ _ x (W x)).re

/-- Explicit one-sixth subspace exclusion, over any complex Hilbert space.
The finite-dimensional matrix version is obtained by choosing EuclideanSpace.
This proves the explicit part, not the sharp 1/2 separation theorem. -/
theorem explicit_exclusion (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : (∑ i, p i) = 1)
    (Q : I → Op H) (hQ : ∀ i, (Q i).adjoint = Q i) (hQQ : ∀ i, Q i * Q i = Q i)
    (hsmall : ‖mean p Q‖ < 1/6) :
    ∃ E : I → Op H, (∀ i, Pos (E i)) ∧ (∑ i, E i) = 1 ∧ ∀ i, E i * Q i = 0 := by
  let R : I → Op H := fun i => 1-Q i
  let T := transform p Q
  have hR (i : I) : star (R i) = R i := by
    have hqi : star (Q i) = Q i := hQ i
    simp only [R, star_sub, star_one, hqi]
  have hsmall' : ‖1-T‖ < 1/2 := by
    have hb := perturbation_norm p hp hsum Q hQ hQQ
    dsimp [T]
    linarith
  have hone : ‖(1 : Op H)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simp
  obtain ⟨W,hW,hnear⟩ := PPTActivationInverse.near_inverse T 1 hsmall' hone
  have hform (V : Op H) : T V = ∑ i, (p i:ℂ) • (R i * V * R i) := transform_apply _ _ _
  have hstar : T (star W) = star (T W) := by
    rw [hform, hform]
    simp only [star_sum, star_smul, Complex.star_def, Complex.conj_ofReal, star_mul, hR, mul_assoc]
  have hdiff : T (star W - W) = 0 := by rw [map_sub, hstar, hW, star_one, sub_self]
  have hWh : star W = W := by
    have ht := (1-T).le_opNorm (star W-W)
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, hdiff, sub_zero] at ht
    by_contra h
    have hn : 0 < ‖star W-W‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    have hf : 1 ≤ ‖1-T‖ := le_of_mul_le_mul_right (by simpa only [one_mul] using ht) hn
    linarith
  have hpW (x : H) : 0 ≤ (@inner ℂ _ _ x (W x)).re := by
    have h1 := re_inner_le_norm (𝕜:=ℂ) x ((1-W) x)
    have h2 := (1-W).le_opNorm x
    have h3 : (@inner ℂ _ _ x ((1-W) x)).re = ‖x‖^2 - (@inner ℂ _ _ x (W x)).re := by
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_right,
        Complex.sub_re]
      have hs : (@inner ℂ _ _ x x).re = ‖x‖^2 :=
        (norm_sq_eq_re_inner (𝕜:=ℂ) x).symm
      rw [hs]
    change (@inner ℂ _ _ x ((1-W) x)).re ≤ ‖x‖ * ‖(1-W) x‖ at h1
    rw [h3] at h1
    rw [norm_sub_rev] at h2
    have h4 := mul_le_mul_of_nonneg_left h2 (norm_nonneg x)
    have h5 := mul_le_mul_of_nonneg_right hnear.le (sq_nonneg ‖x‖)
    nlinarith
  let E := fun i => (p i:ℂ) • (R i * W * R i)
  refine ⟨E,fun i => ?_,(hform W).symm.trans hW,fun i => ?_⟩
  · constructor
    · change star (E i) = E i
      simp only [E, star_smul, Complex.star_def, Complex.conj_ofReal, star_mul, hR, hWh, mul_assoc]
    · intro x
      have hRi : (R i).adjoint = R i := hR i
      have hinner : @inner ℂ _ _ x (R i (W (R i x))) = @inner ℂ _ _ (R i x) (W (R i x)) :=
        (congrArg (fun U : Op H => @inner ℂ _ _ x (U (W (R i x)))) hRi).symm.trans
          (ContinuousLinearMap.adjoint_inner_right _ _ _)
      simp only [E, ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply,
        inner_smul_right, hinner, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      exact mul_nonneg (hp i) (hpW _)
  · simp [E,R,smul_mul_assoc,mul_assoc,sub_mul,hQQ]

#print axioms explicit_exclusion
end
end PPTActivationExclusion
