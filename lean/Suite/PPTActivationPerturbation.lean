import Suite.PPTActivationOperator
import Suite.PPTActivationInverse

open scoped BigOperators InnerProductSpace
namespace PPTActivationPerturbation
noncomputable section

open PPTActivationOperator
variable {I H : Type*} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

def single (S : Op H) : Op H →L[ℂ] Op H :=
  LinearMap.mkContinuous {
    toFun W := S*W*S
    map_add' W₁ W₂ := by simp only [mul_add, add_mul]
    map_smul' z W := by simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc]
  } (‖S‖^2) (by
    intro W
    change ‖S * W * S‖ ≤ ‖S‖ ^ 2 * ‖W‖
    calc
      _ ≤ ‖S * W‖ * ‖S‖ := norm_mul_le _ _
      _ ≤ (‖S‖ * ‖W‖) * ‖S‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = _ := by ring)

def transform (p : I → ℝ) (Q : I → Op H) : Op H →L[ℂ] Op H :=
  ∑ i, (p i:ℂ) • single (1-Q i)

theorem transform_apply (p : I → ℝ) (Q : I → Op H) (W : Op H) :
    transform p Q W = sandwich p (fun i => 1-Q i) W := by
  simp only [transform, sandwich, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply] <;> rfl

private theorem expand_transform (p : I → ℝ) (hsum : (∑ i, p i) = 1)
    (Q : I → Op H) (W : Op H) :
    W - transform p Q W = mean p Q * W + W * mean p Q - sandwich p Q W := by
  have he (i : I) : (1-Q i) * W * (1-Q i) =
      W - Q i*W - W*Q i + Q i*W*Q i := by noncomm_ring
  rw [transform_apply]
  simp only [sandwich, he, smul_add, smul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hW : (∑ i, (p i:ℂ) • W) = W := by
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_smul]
  have hleft : (∑ i, (p i:ℂ) • (Q i * W)) = mean p Q * W := by
    simp only [mean, Finset.sum_mul, smul_mul_assoc]
  have hright : (∑ i, (p i:ℂ) • (W * Q i)) = W * mean p Q := by
    simp only [mean, Finset.mul_sum, mul_smul_comm]
  rw [hW,hleft,hright]
  abel

/-- Full 3 factor in the explicit 1/6 exclusion criterion. -/
theorem perturbation_norm (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : (∑ i, p i) = 1)
    (Q : I → Op H) (hQ : ∀ i, (Q i).adjoint = Q i) (hQQ : ∀ i, Q i * Q i = Q i) :
    ‖1 - transform p Q‖ ≤ 3 * ‖mean p Q‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun W => ?_)
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, expand_transform p hsum]
  have hbound := (norm_sub_le (mean p Q * W + W * mean p Q) (sandwich p Q W)).trans
    (add_le_add_right (norm_add_le (mean p Q * W) (W * mean p Q)) _)
  have hsum' := add_le_add (add_le_add (norm_mul_le (mean p Q) W)
    (norm_mul_le W (mean p Q))) (sandwich_norm p hp Q hQ hQQ W)
  refine hbound.trans (hsum'.trans_eq ?_)
  ring

#print axioms perturbation_norm
end
end PPTActivationPerturbation
