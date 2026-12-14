import Suite.RankV10EdgeSaturatedGenericPeel
import Suite.RankV10EdgeFullMarginalKernel
import Suite.RankV10LiteralMatrixEdgeBoundBase
open scoped Matrix InnerProductSpace ComplexOrder
namespace PPTRank
open TilesEdge
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 250000

/-- Matrix-only saturated edge step, constructing the actual retained packet
from the PSD factorization, with no extra classification premise. -/
theorem literal_saturated_edge_matrix_first_peel
    {I J : Type} [Fintype I] [Fintype J]
    (X : Matrix (I×J) (I×J) ℂ) (d : ℕ)
    (hp : X.PosSemidef) (hpp : (partialFirst X).PosSemidef)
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
  letI : InnerProductSpace ℂ (EuclideanSpace ℂ (I×J)) :=
    PiLp.innerProductSpace (𝕜:=ℂ) (fun _ : I×J=>ℂ)
  obtain ⟨M,Mp,hM,hMp,g⟩ := ppt_has_crossed_columns X hp hpp
  let C := exactSpanFamily (euclideanColumn M)
  let k : (I→ℂ)→ₛₗ[starRingEnd ℂ] (I→ℂ) :=
    { toFun := fun x i => star (x i)
      map_add' := fun x y => funext fun i => by simp
      map_smul' := fun c x => funext fun i => by
        change star (c*x i)=star c*star (x i)
        rw [star_mul,mul_comm] }
  let Cp := (exactSpanFamily (euclideanColumn Mp)).comp k
  have gc : CrossGram (fun a b => C a b) (fun a b => Cp a b) := exactSpanFamily_cross _ _ g
  let a := Pi.basisFun ℂ I
  let b := Pi.basisFun ℂ J
  have hG : X=actualGramMatrix (fun p : I×J => C (a p.1) (b p.2)) :=
    exactSpanFamily_actualGram X M hM
  have kX (x : I→ℂ) (y : J→ℂ) (h : C x y=0) :
    X*ᵥ (fun p : I×J => x p.1*y p.2)=0 := exactSpanFamily_contract_kernel X M hM x y h
  have fa (x : I→ℂ) (hx : ∀ y,C x y=0) : x=0 :=
    first_full_marginal_excludes_common_product_kernel X aF x (fun y => kX x y (hx y))
  have fb (y : J→ℂ) (hy : ∀ x,C x y=0) : y=0 :=
    second_full_marginal_excludes_common_product_kernel X bF y (fun x => kX x y (hy x))
  exact @saturated_edge_actual_first_ppt_peel (I→ℂ) (J→ℂ)
    (Submodule.span ℂ (Set.range (euclideanColumn M)))
    (Submodule.span ℂ (Set.range (euclideanColumn Mp))) I J
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    C Cp gc fa fb d a b X hG (exact_span_family_basis_spans (euclideanColumn M)) ha edge aF bF xRank

#print axioms literal_saturated_edge_matrix_first_peel
end PPTRank
