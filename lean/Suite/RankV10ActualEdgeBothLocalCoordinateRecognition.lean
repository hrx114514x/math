import Suite.RankV10ActualEdgeLocalMatrixConcatenation
import Suite.RankV10ActualEdgePeelFiniteRecurrence
namespace PPTRank
open scoped Matrix BigOperators Kronecker
set_option maxHeartbeats 2400000

/-- The terminal matrix recognition step of the forward equality
classification. From the actual edge peel family's local marginal
ranges and the actual constituent congruences, construct one pair
of invertible local coordinate changes realizing the block sum. -/
theorem actual_edge_peel_family_recognizes_one_literal_rectangular_direct_sum
    {K A B : Type*} [Fintype K] [Fintype A] [Fintype B] {I J : K→Type*}
    [∀ k,Fintype (I k)] [∀ k,Fintype (J k)]
    (X : Matrix (A×B) (A×B) ℂ)
    (Y : K→Matrix (A×B) (A×B) ℂ) (hX : (∑ k,Y k)=X)
    (D : ∀ k,Matrix (I k×J k) (I k×J k) ℂ)
    (L : ∀ k,Matrix A (I k) ℂ) (R : ∀ k,Matrix B (J k) ℂ)
    (hi : ∀ k,Function.Injective (L k).mulVecLin)
    (hj : ∀ k,Function.Injective (R k).mulVecLin)
    (hL : ∀ k,LinearMap.range (L k).mulVecLin=edgeFirstSupport (Y k))
    (hR : ∀ k,LinearMap.range (R k).mulVecLin=edgeSecondSupport (Y k))
    (coverA : (⨆ k,edgeFirstSupport (Y k))=⊤)
    (coverB : (⨆ k,edgeSecondSupport (Y k))=⊤)
    (dimA : (∑ k,Module.finrank ℂ (edgeFirstSupport (Y k)))=Fintype.card A)
    (dimB : (∑ k,Module.finrank ℂ (edgeSecondSupport (Y k)))=Fintype.card B)
    (lift : ∀ k,Y k=(L k⊗ₖR k)*D k*(L k⊗ₖR k)ᴴ) :
    ∃ (l : ((Σ k,I k)→ℂ) ≃ₗ[ℂ] (A→ℂ))
      (r : ((Σ k,J k)→ℂ) ≃ₗ[ℂ] (B→ℂ)),
      (∀ x,l x=(actualConcatenatedLocalMatrix L)*ᵥx) ∧
      (∀ x,r x=(actualConcatenatedLocalMatrix R)*ᵥx) ∧
      let T := (actualConcatenatedLocalMatrix L)⊗ₖ(actualConcatenatedLocalMatrix R)
      X=T*actualDependentRectangleBlockSum D*Tᴴ := by
  classical
  have lS : (⨆ k,LinearMap.range (L k).mulVecLin)=⊤ := by simpa only [hL] using coverA
  have rS : (⨆ k,LinearMap.range (R k).mulVecLin)=⊤ := by simpa only [hR] using coverB
  have lD : (∑ k,Module.finrank ℂ (LinearMap.range (L k).mulVecLin))=Fintype.card A := by
    apply Eq.trans _ dimA
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun S : Submodule ℂ (A→ℂ)=>Module.finrank ℂ S) (hL i)
  have rD : (∑ k,Module.finrank ℂ (LinearMap.range (R k).mulVecLin))=Fintype.card B := by
    apply Eq.trans _ dimB
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun S : Submodule ℂ (B→ℂ)=>Module.finrank ℂ S) (hR i)
  obtain ⟨l,la⟩ := actual_concatenated_local_matrix_is_genuine_linear_change L hi lS lD
  obtain ⟨r,ra⟩ := actual_concatenated_local_matrix_is_genuine_linear_change R hj rS rD
  refine ⟨l,r,la,ra,?_⟩
  intro T
  rw [actual_heterogeneous_block_sum_under_one_pair_of_local_maps,←hX]
  exact Finset.sum_congr rfl (fun k _=>lift k)

#print axioms actual_edge_peel_family_recognizes_one_literal_rectangular_direct_sum
end PPTRank
