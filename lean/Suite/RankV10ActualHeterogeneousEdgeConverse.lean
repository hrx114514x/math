import Suite.RankV10ActualHeterogeneousEdgePPT
import Suite.RankV10ActualHeterogeneousEdgeFullLocal
namespace PPTRank
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 3200000

/-- Original equality converse in literal simultaneous, heterogeneous
local coordinates. Every constituent is genuinely full and
product-free, of actual ranks (3,n_k) and rank n_k+1. -/
theorem actual_heterogeneous_product_free_rectangles_attain_edge_equality
    {K : Type} [Fintype K] {I J : K→Type}
    [∀ i,Fintype (I i)] [∀ i,Fintype (J i)]
    (X : Matrix ((Σ k,I k)×(Σ k,J k)) ((Σ k,I k)×(Σ k,J k)) ℂ)
    (hX : ActualDiagonalRectangleSupport X)
    (psd : ∀ k,let E := actualDependentRectangleEmbedding I J k
      (X.submatrix E E).PosSemidef)
    (ppt : ∀ k,let E := actualDependentRectangleEmbedding I J k
      (partialFirst (X.submatrix E E)).PosSemidef)
    (free : ∀ (k : K) (a : I k→ℂ) (b : J k→ℂ),(fun p : I k×J k=>a p.1*b p.2)≠0 →
      let E := actualDependentRectangleEmbedding I J k
      (fun p : I k×J k=>a p.1*b p.2)∉LinearMap.range (X.submatrix E E).mulVecLin)
    (hI : ∀ k,let E := actualDependentRectangleEmbedding I J k
      ∀ x : I k→ℂ,(∀ y : J k→ℂ,(X.submatrix E E)*ᵥ(fun p : I k×J k=>x p.1*y p.2)=0)→x=0)
    (hJ : ∀ k,let E := actualDependentRectangleEmbedding I J k
      ∀ y : J k→ℂ,(∀ x : I k→ℂ,(X.submatrix E E)*ᵥ(fun p : I k×J k=>x p.1*y p.2)=0)→y=0)
    (a3 : ∀ k,Fintype.card (I k)=3)
    (rank : ∀ k,let E := actualDependentRectangleEmbedding I J k
      Module.finrank ℂ (LinearMap.range (X.submatrix E E).mulVecLin)=Fintype.card (J k)+1) :
    X.PosSemidef ∧ (partialFirst X).PosSemidef ∧ LiteralPPTEdge X ∧
    (∀ x : (Σ k,I k)→ℂ,(∀ y : (Σ k,J k)→ℂ,X*ᵥ(fun p : (Σ k,I k)×(Σ k,J k)=>x p.1*y p.2)=0)→x=0) ∧
    (∀ y : (Σ k,J k)→ℂ,(∀ x : (Σ k,I k)→ℂ,X*ᵥ(fun p : (Σ k,I k)×(Σ k,J k)=>x p.1*y p.2)=0)→y=0) ∧
    Fintype.card (Σ k,I k)=3*Fintype.card K ∧
    Module.finrank ℂ (LinearMap.range X.mulVecLin)=Fintype.card (Σ k,J k)+Fintype.card K := by
  classical
  obtain ⟨h,hp⟩ := actual_dependent_rectangles_ppt_of_ppt_each X hX psd ppt
  obtain ⟨a,b⟩ := actual_dependent_rectangles_full_both_local_supports X hX hI hJ
  have he : LiteralPPTEdge X := fun x y hn hr=>
    (actual_dependent_rectangle_total_is_product_free X hX free x y hn hr).elim
  refine ⟨h,hp,he,a,b,?_,?_⟩
  · rw [Fintype.card_sigma]
    simp [a3,mul_comm]
  · rw [actual_dependent_rectangles_matrix_rank_adds X hX,Fintype.card_sigma]
    simp_rw [rank]
    rw [Finset.sum_add_distrib]
    simp

#print axioms actual_heterogeneous_product_free_rectangles_attain_edge_equality
end PPTRank
