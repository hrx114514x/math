import Suite.RankV10EdgeActualMarginalSupports
import Suite.RankV10EdgeArbitraryLocalSupportCap
open scoped Matrix ComplexOrder
namespace PPTRank
open TilesEdge

/-- An exact rank-(q+1), first-rank-three PPT peel of a saturated edge
matrix forces actual complementary supports, independently of the
construction of the retained core packet. -/
theorem actual_edge_peeled_summand_complementary_supports
    {I J : Type} [Fintype I] [Fintype J]
    (X Y Z : Matrix (I×J) (I×J) ℂ) (d : ℕ) (sum : Y+Z=X)
    (y : Y.PosSemidef) (yp : (partialFirst Y).PosSemidef)
    (z : Z.PosSemidef) (zp : (partialFirst Z).PosSemidef)
    (edge : LiteralPPTEdge (I:=I) (J:=J) X)
    (ha : Fintype.card I=3*(d+1))
    (aFull : LinearMap.range (firstMarginal X).mulVecLin=⊤)
    (bFull : LinearMap.range (secondMarginal X).mulVecLin=⊤)
    (fullRank : Module.finrank ℂ (LinearMap.range X.mulVecLin)=Fintype.card J+(d+1))
    (haY : Module.finrank ℂ (LinearMap.range (firstMarginal Y).mulVecLin)=3)
    (coreRank : Module.finrank ℂ (LinearMap.range Y.mulVecLin)=
      Module.finrank ℂ (LinearMap.range (secondMarginal Y).mulVecLin)+1)
    (rankAdd : Module.finrank ℂ (LinearMap.range Y.mulVecLin)+
      Module.finrank ℂ (LinearMap.range Z.mulVecLin)=
      Module.finrank ℂ (LinearMap.range X.mulVecLin)) :
    LiteralPPTEdge (I:=I) (J:=J) Z ∧
    IsCompl (LinearMap.range (firstMarginal Y).mulVecLin) (LinearMap.range (firstMarginal Z).mulVecLin) ∧
    IsCompl (LinearMap.range (secondMarginal Y).mulVecLin) (LinearMap.range (secondMarginal Z).mulVecLin) ∧
    Module.finrank ℂ (LinearMap.range (firstMarginal Z).mulVecLin)=3*d ∧
    Module.finrank ℂ (LinearMap.range (secondMarginal Z).mulVecLin)=
      Fintype.card J - Module.finrank ℂ (LinearMap.range (secondMarginal Y).mulVecLin) ∧
    Module.finrank ℂ (LinearMap.range Z.mulVecLin)=
      Module.finrank ℂ (LinearMap.range (secondMarginal Z).mulVecLin)+d := by
  have hz : LiteralPPTEdge (I:=I) (J:=J) Z :=
    literal_edge_inherited_by_ppt_summand Z Y z y zp yp (by rwa [add_comm,sum])
  obtain ⟨localLe, cap⟩ := literal_ppt_edge_marginal_rank_cap Z z zp hz
  refine ⟨hz,actual_saturated_edge_marginal_support_complements Y Z y z d ha haY
    (by rwa [sum]) (by rwa [sum]) (by rwa [sum]) coreRank (by rwa [sum]) localLe cap⟩

#print axioms actual_edge_peeled_summand_complementary_supports
end PPTRank
