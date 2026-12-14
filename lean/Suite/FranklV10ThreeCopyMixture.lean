import Suite.FranklV10ShiftTensor

namespace FranklV10ThreeCopyMixture
open Finset FranklV10ShiftTensor
noncomputable section
variable {A Θ : Type*} [Fintype A] [DecidableEq A] [Fintype Θ]

theorem tensor_fixed_coordinate (p : A→ℝ) (hp : ∑ a,p a=1) {n : ℕ} (i : Fin n) (a : A) :
    (∑ x∈univ.filter (fun x : Fin n→A => x i=a),tensorMass p n x)=p a := by
  let w : Fin n→A→ℝ := fun j z => if j=i ∧ z≠a then 0 else p z
  have he (x : Fin n→A) : (if x i=a then tensorMass p n x else 0)=∏ j,w j (x j) := by
    by_cases hx : x i=a
    · rw [if_pos hx]
      unfold tensorMass
      apply prod_congr rfl
      intro j _
      by_cases hj : j=i
      · subst j
        simp [w,hx]
      · simp [w,hj]
    · rw [if_neg hx]
      symm
      apply prod_eq_zero (mem_univ i)
      simp [w,hx]
  rw [sum_filter]
  simp_rw [he]
  rw [← Fintype.prod_sum w,prod_eq_single i]
  · unfold w
    simp only [true_and]
    rw [sum_eq_single a]
    · simp
    · intro z _ hz
      simp [hz]
    · simp
  · intro j _ hj
    simp [w,hj,hp]
  · simp

def iidMixture (w : Θ→ℝ) (p : Θ→A→ℝ) (n : ℕ) (x : Fin n→A) :=
  ∑ θ,w θ*tensorMass (p θ) n x

theorem iidMixture_nonneg (w : Θ→ℝ) (p : Θ→A→ℝ)
    (hw : ∀ θ,0≤w θ) (hp : ∀ θ a,0≤p θ a) (n : ℕ) (x : Fin n→A) :
    0 ≤ iidMixture w p n x := by
  unfold iidMixture tensorMass
  exact sum_nonneg (fun θ _ => mul_nonneg (hw θ) (prod_nonneg (fun i _ => hp θ (x i))))

theorem iidMixture_normalized (w : Θ→ℝ) (p : Θ→A→ℝ)
    (hw : ∑ θ,w θ=1) (hp : ∀ θ,∑ a,p θ a=1) (n : ℕ) :
    ∑ x : Fin n→A,iidMixture w p n x=1 := by
  unfold iidMixture
  rw [sum_comm]
  simp [←mul_sum,tensor_normalized,hw,hp]

/-- Every arm in the finite conditionally-iid model has exactly its
barycenter as marginal, for every arity. -/
theorem iidMixture_marginal (w : Θ→ℝ) (p : Θ→A→ℝ)
    (hp : ∀ θ,∑ a,p θ a=1) {n : ℕ} (i : Fin n) (a : A) :
    (∑ x∈univ.filter (fun x : Fin n→A => x i=a),iidMixture w p n x)=∑ θ,w θ*p θ a := by
  unfold iidMixture
  rw [sum_comm]
  simp_rw [←mul_sum,tensor_fixed_coordinate _ (hp _) i a]

end
end FranklV10ThreeCopyMixture
#print axioms FranklV10ThreeCopyMixture.iidMixture_normalized
#print axioms FranklV10ThreeCopyMixture.iidMixture_marginal
