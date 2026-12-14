import Suite.RankV10TensorRectangleDirectSumMarginals
namespace PPTRank
open scoped Matrix BigOperators Classical ComplexOrder
namespace TilesEdge
open PPTTiles
set_option maxHeartbeats 4300000
/-- Literal attaining examples for the edge bound at every d≥1.
The ranks are those of the actual two marginal matrices and of
the whole operator, not the dimensions of padded input spaces. -/
theorem tiles_copies_attain_literal_edge_three_surplus
    (d : ℕ) (hd : 0<d) :
    ∃ X : Matrix ((Fin d×I)×(Fin d×I)) ((Fin d×I)×(Fin d×I)) ℂ,
      X≠0 ∧ X.PosSemidef ∧ (partialFirst X).PosSemidef ∧ LiteralPPTEdge X ∧
      Module.finrank ℂ (LinearMap.range (firstMarginal X).mulVecLin)=3*d ∧
      Module.finrank ℂ (LinearMap.range (secondMarginal X).mulVecLin)=3*d ∧
      Module.finrank ℂ (LinearMap.range X.mulVecLin)=4*d := by
  classical
  let X := tensorRectangleDirectSum (fun _ : Fin d => seedC)
  have ppt : (partialFirst seedC).PosSemidef := by
    have same : partialFirst seedC=seedC := fixed_left
    rw [same]
    exact seedC_psd
  have H := tensor_rectangle_direct_sum_ppt (fun _ : Fin d => seedC) (fun _ => seedC_psd) (fun _ => ppt)
  have hR : Module.finrank ℂ (LinearMap.range X.mulVecLin)=4*d := by
    have h := tensor_rectangle_direct_sum_rank_of_idempotents (fun _ : Fin d => seedC) (fun _ => seedC_idempotent)
    simpa [X,tiles_actual_rank_four,mul_comm] using h
  have hX : X≠0 := by
    intro H
    have K : X.mulVecLin=0 := by
      apply LinearMap.ext
      intro z
      rw [H]
      simp
    rw [K,LinearMap.range_zero,finrank_bot] at hR
    omega
  have hEdge : LiteralPPTEdge X := by
    intro a b hab H
    exact False.elim (tensor_rectangle_direct_sum_product_free (fun _ : Fin d => seedC)
      (fun _ a b H => seed_literal_product_free a b H) a b hab H)
  obtain ⟨ha,hb⟩ := tensor_rectangle_direct_sum_marginals_injective (fun _ : Fin d => seedC)
    (fun _ => tiles_actual_marginals_injective.1) (fun _ => tiles_actual_marginals_injective.2)
  have first : Module.finrank ℂ (LinearMap.range (firstMarginal X).mulVecLin)=3*d := by
    rw [LinearMap.finrank_range_of_inj ha,Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,mul_comm]
  have second : Module.finrank ℂ (LinearMap.range (secondMarginal X).mulVecLin)=3*d := by
    rw [LinearMap.finrank_range_of_inj hb,Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,mul_comm]
  exact ⟨X,hX,H.1,H.2,hEdge,first,second,hR⟩
#print axioms tiles_copies_attain_literal_edge_three_surplus
end TilesEdge
end PPTRank

