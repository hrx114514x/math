import Suite.RankV10BinaryPencilCofactors
import Suite.RankV10PointKernelMinorOrder

namespace PPTRank
open scoped Matrix BigOperators
set_option maxHeartbeats 2300000

/-- The leading degree-k part of the literal signed maximal-minor
row annihilates the constant evaluated image. Hence any coordinate
axis in that image has an extra vanishing order. This is the source
line-division step below norm-one saturation. -/
theorem signed_minor_axis_has_extra_order_of_constant_image
    {R : Type*} [CommRing R] {n : ℕ} (m : Ideal R) (k : ℕ)
    (A P : Matrix (Fin (n+1)) (Fin n) R)
    (hP : ∀ i j, P i j-A i j ∈ m)
    (hF : ∀ i, signedTallMaximalMinors A i ∈ m^k)
    (i : Fin (n+1)) (v : Fin n → R)
    (hi : P *ᵥ v = Pi.single i 1) :
    signedTallMaximalMinors A i ∈ m^(k+1) := by
  classical
  let F := signedTallMaximalMinors A
  let I := m^(k+1)
  have hzero := signed_tall_maximal_minors_kernel A
  have hrow' (j : Fin n) : ∑ l, F l * P l j ∈ I := by
    have hz := congrFun hzero j
    change (∑ l, A l j * F l) = 0 at hz
    have hz' : (∑ l, F l * A l j) = 0 := by simpa only [mul_comm] using hz
    rw [← sub_zero (∑ l, F l * P l j),← hz',← Finset.sum_sub_distrib]
    apply Ideal.sum_mem
    intro l _
    rw [← mul_sub]
    exact (by simpa only [I,pow_succ] using Ideal.mul_mem_mul (hF l) (hP l j))
  have hf : (F ⬝ᵥ (P *ᵥ v)) ∈ I := by
    rw [Matrix.dotProduct_mulVec]
    apply Ideal.sum_mem
    intro j _
    exact I.mul_mem_right _ (hrow' j)
  rw [hi] at hf
  change F i ∈ I
  simpa [dotProduct,Pi.single_apply] using hf

/-- At a literal affine kernel-nullity node, a coordinate axis in the
evaluated column range forces vanishing of its cofactor to one
higher order than the ordinary nullity bound. -/
theorem affine_nullity_cofactor_axis_in_evaluated_range_has_extra_order
    {σ : Type*} {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin n) (MvPolynomial σ ℂ))
    (x : σ → ℂ) (i : Fin (n+1))
    (hi : Pi.single i (1:ℂ) ∈ LinearMap.range (A.map (MvPolynomial.eval x)).mulVecLin) :
    signedTallMaximalMinors A i ∈ (affineJetPointIdeal x)^
      (Module.finrank ℂ (LinearMap.ker (A.map (MvPolynomial.eval x)).mulVecLin)+1) := by
  classical
  let N := A.map (MvPolynomial.eval x)
  let P := N.map (MvPolynomial.C : ℂ →+* MvPolynomial σ ℂ)
  obtain ⟨v,hv⟩ := hi
  let w : Fin n → MvPolynomial σ ℂ := MvPolynomial.C ∘ v
  have hW : P *ᵥ w = Pi.single i 1 := by
    have h := funext (RingHom.map_mulVec (MvPolynomial.C : ℂ →+* MvPolynomial σ ℂ) N v)
    change ((MvPolynomial.C : ℂ →+* MvPolynomial σ ℂ) ∘ (N *ᵥ v)) = P *ᵥ w at h
    change N *ᵥ v = Pi.single i 1 at hv
    rw [hv] at h
    rw [← h]
    funext l
    by_cases H : l=i <;> simp [Pi.single_apply,H]
  apply signed_minor_axis_has_extra_order_of_constant_image (affineJetPointIdeal x) _ A P _ _ i w hW
  · intro a b
    change MvPolynomial.eval x (P a b-A a b) = 0
    simp [P,N,map_sub,MvPolynomial.eval_C]
  · intro a
    apply maximal_minor_ideal_le_affine_point_power_of_kernel A x
    exact Ideal.subset_span ⟨a,rfl⟩

#print axioms signed_minor_axis_has_extra_order_of_constant_image
#print axioms affine_nullity_cofactor_axis_in_evaluated_range_has_extra_order
end PPTRank
