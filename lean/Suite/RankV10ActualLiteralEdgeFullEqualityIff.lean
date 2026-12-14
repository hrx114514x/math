import Suite.RankV10EdgeActualAmbientFinal
import Suite.RankV10ActualEdgeRecurrenceRecognizesDirectSum
namespace PPTRank
open scoped Matrix ComplexOrder BigOperators Kronecker
set_option maxHeartbeats 2200000

/-- Original equality classification: for the literal full-local-rank
PPT edge matrix of rank n+d, first rank 3d is equivalent to a direct
sum of d product-free, true (3,n_k), rank-(n_k+1) PPT blocks after
one pair of invertible local coordinate changes. -/
theorem literal_full_ppt_edge_rank_equality_iff_heterogeneous_direct_sum
    {A B : Type} [Fintype A] [Fintype B]
    (X : Matrix (A×B) (A×B) ℂ) (d : ℕ)
    (psd : X.PosSemidef) (ppt : (partialFirst X).PosSemidef)
    (edge : LiteralPPTEdge (I:=A) (J:=B) X)
    (fullA : edgeFirstSupport X=⊤) (fullB : edgeSecondSupport X=⊤)
    (rank : Module.finrank ℂ (LinearMap.range X.mulVecLin)=Fintype.card B+d) :
    Fintype.card A=3*d ↔
    ∃ (n : Fin d→ℕ) (D : ∀ k,Matrix (Fin 3×Fin (n k)) (Fin 3×Fin (n k)) ℂ)
      (L : Matrix A (Σ k : Fin d,Fin 3) ℂ)
      (R : Matrix B (Σ k : Fin d,Fin (n k)) ℂ),
      Function.Bijective L.mulVecLin ∧ Function.Bijective R.mulVecLin ∧
      X=(L⊗ₖR)*actualDependentRectangleBlockSum D*(L⊗ₖR)ᴴ ∧
      ∀ k,(D k).PosSemidef ∧ (partialFirst (D k)).PosSemidef ∧ EdgeLiteralProductFree (D k) ∧
        LinearMap.range (TilesEdge.firstMarginal (D k)).mulVecLin=⊤ ∧
        LinearMap.range (TilesEdge.secondMarginal (D k)).mulVecLin=⊤ ∧
        Module.finrank ℂ (LinearMap.range (D k).mulVecLin)=n k+1 := by
  classical
  constructor
  · intro sat
    have a : Module.finrank ℂ (edgeFirstSupport X)=Fintype.card A := by
      rw [fullA,finrank_top,Module.finrank_fintype_fun_eq_card]
    have b : Module.finrank ℂ (edgeSecondSupport X)=Fintype.card B := by
      rw [fullB,finrank_top,Module.finrank_fintype_fun_eq_card]
    obtain ⟨Y,sum,blocks,spA,spB,dimA,dimB⟩ :=
      literal_edge_saturation_gives_finite_product_free_components d X psd ppt edge
        (a.trans sat) (by rwa [b])
    exact actual_edge_finite_peel_is_literal_direct_sum_after_local_changes X Y sum blocks
      (spA.trans fullA) (spB.trans fullB) (dimA.trans a) (dimB.trans b)
  · rintro ⟨n,D,L,R,hL,hR,congr,blocks⟩
    have h := (LinearEquiv.ofBijective L.mulVecLin hL).finrank_eq
    rw [Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card,Fintype.card_sigma] at h
    simpa [mul_comm] using h.symm

#print axioms literal_full_ppt_edge_rank_equality_iff_heterogeneous_direct_sum
end PPTRank
