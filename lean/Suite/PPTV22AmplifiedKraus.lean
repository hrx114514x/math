import Suite.PPTV15SeparablePostcompose
import Suite.PPTV22TraceProjective

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
variable {A B I R : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype R]
variable [DecidableEq A] [DecidableEq B] [DecidableEq R]
local notation "M" => Matrix (R×A) (R×A) ℂ

theorem amp_quadSize_split (K : Matrix B A ℂ) (u : R×A→ℂ) :
    quadSize (((1:Matrix R R ℂ) ⊗ₖ K)*ᵥu) =
      ∑ r : R, quadSize (K*ᵥ(fun a => u (r,a))) := by
  rw [quadSize,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  rw [quadSize]
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,Matrix.one_apply]
  rw [Finset.sum_eq_single r]
  · simp
  · intro r' _ h; simp [Ne.symm h]
  · simp

theorem amp_kraus_quadSize (K : I→Matrix B A ℂ)
    (ht : ∀ X : Matrix A A ℂ, (∑ i,K i*X*(K i)ᴴ).trace=X.trace) (u : R×A→ℂ) :
    ∑ i, quadSize ((((1:Matrix R R ℂ) ⊗ₖ K i))*ᵥu)=quadSize u := by
  simp_rw [amp_quadSize_split]
  rw [Finset.sum_comm]
  simp_rw [kraus_complete_quadSize K ht]
  simp only [quadSize,Fintype.sum_prod_type]

theorem amp_kraus_outer_cost (K : I→Matrix B A ℂ)
    (ht : ∀ X : Matrix A A ℂ, (∑ i,K i*X*(K i)ᴴ).trace=X.trace)
    (u v : R×A→ℂ) :
    ∑ i, quadRoot (((1:Matrix R R ℂ) ⊗ₖ K i)*ᵥu)*quadRoot (((1:Matrix R R ℂ) ⊗ₖ K i)*ᵥv)
      ≤ quadRoot u*quadRoot v := by
  have z := Finset.sum_mul_sq_le_sq_mul_sq (R:=ℝ) Finset.univ
    (fun i => quadRoot (((1:Matrix R R ℂ) ⊗ₖ K i)*ᵥu))
    (fun i => quadRoot (((1:Matrix R R ℂ) ⊗ₖ K i)*ᵥv))
  simp_rw [quadRoot_sq,amp_kraus_quadSize K ht] at z
  have p : 0≤quadRoot u*quadRoot v := mul_nonneg (quadRoot_nonneg _) (quadRoot_nonneg _)
  have q : (quadRoot u*quadRoot v)^2=quadSize u*quadSize v := by rw [mul_pow,quadRoot_sq,quadRoot_sq]
  rw [← q] at z
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) p z

/-- The true identity-on-reference amplification in the fixed bases. -/
def amplifyChannel (G : Matrix A A ℂ→ₗ[ℂ]Matrix B B ℂ) (X : M) :
    Matrix (R×B) (R×B) ℂ :=
  fun p q => G (Matrix.of (fun a a' => X (p.1,a) (q.1,a'))) p.2 q.2

theorem amplify_actual_kraus (G : Matrix A A ℂ→ₗ[ℂ]Matrix B B ℂ)
    (K : I→Matrix B A ℂ) (hk : ∀ X, G X=∑ i,K i*X*(K i)ᴴ) (X : M) :
    amplifyChannel G X=∑ i, ((1:Matrix R R ℂ) ⊗ₖ K i)*X*((1:Matrix R R ℂ) ⊗ₖ K i)ᴴ := by
  ext p q
  simp only [amplifyChannel,hk,Matrix.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => (bob_local_congruence_block (K i) X p q).symm)

#print axioms amp_kraus_outer_cost
#print axioms amplify_actual_kraus
end
end LeanSuite.PPTSlot
