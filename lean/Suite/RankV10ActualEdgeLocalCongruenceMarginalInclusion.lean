import Suite.RankV10ActualEdgeBothLocalCoordinateRecognition
namespace PPTRank
open scoped Matrix BigOperators Kronecker
set_option maxHeartbeats 2600000

/-- Every actual ambient marginal column of a local congruence
lies in the corresponding local embedding range. No positivity,
injectivity, or chosen orthogonal basis is required for inclusion. -/
theorem actual_local_congruence_marginal_ranges_le_embeddings
    {A B I J : Type*} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
    (L : Matrix A I ℂ) (R : Matrix B J ℂ) (D : Matrix (I×J) (I×J) ℂ) :
    let X := (L⊗ₖR)*D*(L⊗ₖR)ᴴ
    edgeFirstSupport X≤LinearMap.range L.mulVecLin ∧
    edgeSecondSupport X≤LinearMap.range R.mulVecLin := by
  classical
  intro X
  let P := D*(L⊗ₖR)ᴴ
  have hX : X=(L⊗ₖR)*P := Matrix.mul_assoc _ _ _
  let W : Matrix I A ℂ := fun i a => ∑ b : B,∑ j : J,R b j*P (i,j) (a,b)
  let Wp : Matrix J B ℂ := fun j b => ∑ a : A,∑ i : I,L a i*P (i,j) (a,b)
  have F : TilesEdge.firstMarginal X=L*W := by
    ext a a'
    change ∑ b : B,X (a,b) (a',b)=∑ i : I,L a i*W i a'
    rw [hX]
    simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,W]
    simp_rw [Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
  have G : TilesEdge.secondMarginal X=R*Wp := by
    ext b b'
    change ∑ a : A,X (a,b) (a,b')=∑ j : J,R b j*Wp j b'
    rw [hX]
    simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,Wp]
    calc
      _ = ∑ a : A,∑ j : J,∑ i : I,L a i*R b j*P (i,j) (a,b') := by
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_comm
      _ = ∑ j : J,∑ a : A,∑ i : I,L a i*R b j*P (i,j) (a,b') := Finset.sum_comm
      _ = _ := by
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro i _
        ring
  constructor
  · rintro z ⟨x,rfl⟩
    refine ⟨W*ᵥx,?_⟩
    change L*ᵥ(W*ᵥx)=(TilesEdge.firstMarginal X)*ᵥx
    rw [F,Matrix.mulVec_mulVec]
  · rintro z ⟨x,rfl⟩
    refine ⟨Wp*ᵥx,?_⟩
    change R*ᵥ(Wp*ᵥx)=(TilesEdge.secondMarginal X)*ᵥx
    rw [G,Matrix.mulVec_mulVec]

/-- Knowing the actual local ranks and injectivity certifies exact
marginal support images, rather than requiring them as assumptions. -/
theorem actual_local_congruence_marginal_ranges_exact_at_full_retained_ranks
    {A B I J : Type*} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
    (L : Matrix A I ℂ) (R : Matrix B J ℂ) (D : Matrix (I×J) (I×J) ℂ)
    (hL : Function.Injective L.mulVecLin) (hR : Function.Injective R.mulVecLin)
    (a : Module.finrank ℂ (edgeFirstSupport ((L⊗ₖR)*D*(L⊗ₖR)ᴴ))=Fintype.card I)
    (b : Module.finrank ℂ (edgeSecondSupport ((L⊗ₖR)*D*(L⊗ₖR)ᴴ))=Fintype.card J) :
    LinearMap.range L.mulVecLin=edgeFirstSupport ((L⊗ₖR)*D*(L⊗ₖR)ᴴ) ∧
    LinearMap.range R.mulVecLin=edgeSecondSupport ((L⊗ₖR)*D*(L⊗ₖR)ᴴ) := by
  obtain ⟨h₁,h₂⟩ := actual_local_congruence_marginal_ranges_le_embeddings L R D
  constructor <;> symm
  · apply Submodule.eq_of_le_of_finrank_eq h₁
    rw [LinearMap.finrank_range_of_inj hL,Module.finrank_fintype_fun_eq_card]
    exact a
  · apply Submodule.eq_of_le_of_finrank_eq h₂
    rw [LinearMap.finrank_range_of_inj hR,Module.finrank_fintype_fun_eq_card]
    exact b

#print axioms actual_local_congruence_marginal_ranges_le_embeddings
#print axioms actual_local_congruence_marginal_ranges_exact_at_full_retained_ranks
end PPTRank
