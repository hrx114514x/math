import Suite.PPTV22PureProjector
import Suite.PPTV15ChoiKraus

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]
variable [DecidableEq A] [DecidableEq B]

theorem outer_congruence_rect (K : Matrix B A ℂ) (u v : A→ℂ) :
    K*pairOuter u v*Kᴴ=pairOuter (K*ᵥu) (K*ᵥv) := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.mulVec,dotProduct,pairOuter,Matrix.conjTranspose_apply,
    map_sum,star_sum,star_mul',Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem trace_outer_self_real (u : A→ℂ) : (pairOuter u u).trace.re=quadSize u := by
  simp [Matrix.trace,Complex.re_sum,pairOuter,quadSize,Complex.mul_conj,Complex.star_def]

theorem kraus_complete_quadSize (K : I→Matrix B A ℂ)
    (ht : ∀ X : Matrix A A ℂ, (∑ i,K i*X*(K i)ᴴ).trace=X.trace) (u : A→ℂ) :
    ∑ i, quadSize (K i*ᵥu)=quadSize u := by
  simpa only [Matrix.trace_sum,Complex.re_sum,outer_congruence_rect,trace_outer_self_real] using
    congrArg Complex.re (ht (pairOuter u u))

theorem kraus_outer_projective_cost (K : I→Matrix B A ℂ)
    (ht : ∀ X : Matrix A A ℂ, (∑ i,K i*X*(K i)ᴴ).trace=X.trace) (u v : A→ℂ) :
    ∑ i, quadRoot (K i*ᵥu)*quadRoot (K i*ᵥv) ≤ quadRoot u*quadRoot v := by
  have z := Finset.sum_mul_sq_le_sq_mul_sq (R:=ℝ) Finset.univ
    (fun i => quadRoot (K i*ᵥu)) (fun i => quadRoot (K i*ᵥv))
  simp_rw [quadRoot_sq,kraus_complete_quadSize K ht] at z
  have p : 0≤quadRoot u*quadRoot v := mul_nonneg (quadRoot_nonneg _) (quadRoot_nonneg _)
  have q : (quadRoot u*quadRoot v)^2=quadSize u*quadSize v := by rw [mul_pow,quadRoot_sq,quadRoot_sq]
  rw [← q] at z
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) p z

#print axioms kraus_outer_projective_cost
end
end LeanSuite.PPTSlot
