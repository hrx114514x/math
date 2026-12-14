import Suite.RankV10EdgeSaturatedCoreExistence
import Suite.RankV10EdgeSaturatedRetainedPacket
open scoped Matrix InnerProductSpace ComplexOrder
namespace PPTRank
open TilesEdge
set_option maxHeartbeats 1200000

/-- The actual saturated edge step, with the retained packet constructed
rather than assumed. The underlying Gram representations are explicit. -/
theorem saturated_edge_actual_first_ppt_peel
    {A B E E' I J : Type} [Fintype I] [Fintype J]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ]B→ₗ[ℂ]E) (Cp : A→ₛₗ[starRingEnd ℂ] B→ₗ[ℂ]E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (fullA : ∀ a,(∀ b,C a b=0)→a=0) (fullB : ∀ b,(∀ a,C a b=0)→b=0)
    (d : ℕ)
    (a : Basis I ℂ A) (b : Basis J ℂ B)
    (X : Matrix (I×J) (I×J) ℂ)
    (hX : X=actualGramMatrix (fun p : I×J => C (a p.1) (b p.2)))
    (spanFull : Submodule.span ℂ (Set.range (fun p : I×J => C (a p.1) (b p.2)))=⊤)
    (ha : Fintype.card I=3*(d+1))
    (edge : LiteralPPTEdge (I:=I) (J:=J) X)
    (aF : LinearMap.range (firstMarginal X).mulVecLin=⊤)
    (bF : LinearMap.range (secondMarginal X).mulVecLin=⊤)
    (xRank : Module.finrank ℂ (LinearMap.range X.mulVecLin)=Fintype.card J+(d+1)) :
    ∃ (Y Z : Matrix (I×J) (I×J) ℂ),
      Y+Z=X ∧ Y.PosSemidef ∧ (partialFirst Y).PosSemidef ∧
      Z.PosSemidef ∧ (partialFirst Z).PosSemidef ∧
      LiteralPPTEdge (I:=I) (J:=J) Z ∧
      Module.finrank ℂ (LinearMap.range (firstMarginal Y).mulVecLin)=3 ∧
      Module.finrank ℂ (LinearMap.range Y.mulVecLin)=
        Module.finrank ℂ (LinearMap.range (secondMarginal Y).mulVecLin)+1 ∧
      IsCompl (LinearMap.range (firstMarginal Y).mulVecLin) (LinearMap.range (firstMarginal Z).mulVecLin) ∧
      IsCompl (LinearMap.range (secondMarginal Y).mulVecLin) (LinearMap.range (secondMarginal Z).mulVecLin) ∧
      Module.finrank ℂ (LinearMap.range (firstMarginal Z).mulVecLin)=3*d ∧
      Module.finrank ℂ (LinearMap.range Z.mulVecLin)=Module.finrank ℂ (LinearMap.range (secondMarginal Z).mulVecLin)+d ∧
      Module.finrank ℂ (LinearMap.range Y.mulVecLin)+Module.finrank ℂ (LinearMap.range Z.mulVecLin)=
        Module.finrank ℂ (LinearMap.range X.mulVecLin) := by
  classical
  have nr := literal_ppt_edge_excludes_matched_product_rows (E':=E') C (fun a => Cp a) g a b X hX edge
  have sat := (Module.finrank_eq_card_basis a).trans ha
  have dimE : Module.finrank ℂ E=Module.finrank ℂ B+(d+1) := by
    rw [hX,matrix_gram_range_finrank_eq_column_span,spanFull,finrank_top,←Module.finrank_eq_card_basis b] at xRank
    exact xRank
  obtain ⟨U,P,T,S,f,D,t,hf,hD,hT,hQ,hMRank,free⟩ :=
    saturated_edge_has_actual_product_free_three_core_packet C Cp g fullA fullB nr
      (d+1) (by omega) dimE sat
  let M := actualGramMatrix (fun p : Fin 3×Fin (Module.finrank ℂ P.retained) =>
    D (t p.1) (Module.finBasis ℂ P.retained p.2))
  obtain ⟨O,H,hH,_,hh⟩ := actual_saturated_edge_with_retained_core_packet_can_peel
    C Cp g U P f hf D S.subtypeₗᵢ hD hT hQ t a b X hX spanFull d ha edge aF bF xRank M rfl hMRank free
  let L := O.subtype.comp (O.linearProjOfIsCompl H hH)
  let Bq := P.retained.subtype.comp P.project
  let Y := actualGramMatrix (fun p : I×J => C (L (a p.1)) (Bq (b p.2)))
  let Z := actualGramMatrix (fun p : I×J => C (a p.1) (b p.2)-C (L (a p.1)) (Bq (b p.2)))
  obtain ⟨sum,y,yp,z,zp,r,radd,ay,by',ez,ca,cb,az,_,rz⟩ := hh
  exact ⟨Y,Z,sum,y,yp,z,zp,ez,ay,r.trans (congrArg (·+1) by'.symm),ca,cb,az,rz,radd⟩

#print axioms saturated_edge_actual_first_ppt_peel
end PPTRank
