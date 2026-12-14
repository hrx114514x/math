import Suite.RankV10ActualEdgePeelFiniteRecurrence
import Suite.RankV10EdgeArbitraryLocalSupportCap
import Suite.RankV10ActualEdgeSummandRankForcesBothComplements
namespace PPTRank
open scoped Matrix ComplexOrder
set_option maxHeartbeats 2000000

/-- Rank saturation after an actual retained peel holds inside its
actual supports even if the ambient local spaces are singular.
No full margin premise is needed, so this step can be iterated
on the very same finite ambient matrix type. -/
theorem actual_edge_peel_relative_complements_and_residual_saturation
    {I J : Type} [Fintype I] [Fintype J]
    (X Y Z : Matrix (I×J) (I×J) ℂ) (d : ℕ) (sum : Y+Z=X)
    (y : Y.PosSemidef) (yp : (partialFirst Y).PosSemidef)
    (z : Z.PosSemidef) (zp : (partialFirst Z).PosSemidef)
    (edge : LiteralPPTEdge (I:=I) (J:=J) X)
    (hA : Module.finrank ℂ (edgeFirstSupport X)=3*(d+1))
    (hR : Module.finrank ℂ (LinearMap.range X.mulVecLin)=Module.finrank ℂ (edgeSecondSupport X)+(d+1))
    (hYa : Module.finrank ℂ (edgeFirstSupport Y)=3)
    (hYr : Module.finrank ℂ (LinearMap.range Y.mulVecLin)=Module.finrank ℂ (edgeSecondSupport Y)+1)
    (rankAdd : Module.finrank ℂ (LinearMap.range Y.mulVecLin)+
      Module.finrank ℂ (LinearMap.range Z.mulVecLin)=Module.finrank ℂ (LinearMap.range X.mulVecLin)) :
    LiteralPPTEdge (I:=I) (J:=J) Z ∧
    edgeFirstSupport Y⊔edgeFirstSupport Z=edgeFirstSupport X ∧
    edgeSecondSupport Y⊔edgeSecondSupport Z=edgeSecondSupport X ∧
    Disjoint (edgeFirstSupport Y) (edgeFirstSupport Z) ∧
    Disjoint (edgeSecondSupport Y) (edgeSecondSupport Z) ∧
    Module.finrank ℂ (edgeFirstSupport Z)=3*d ∧
    Module.finrank ℂ (LinearMap.range Z.mulVecLin)=Module.finrank ℂ (edgeSecondSupport Z)+d := by
  have he : LiteralPPTEdge (I:=I) (J:=J) Z :=
    literal_edge_inherited_by_ppt_summand Z Y z y zp yp (by rwa [add_comm,sum])
  obtain ⟨aJoin,bJoin⟩ := actual_marginal_supports_of_ppt_sum Y Z y z
  have aj : edgeFirstSupport Y⊔edgeFirstSupport Z=edgeFirstSupport X := by
    rw [←sum]
    exact aJoin.symm
  have bj : edgeSecondSupport Y⊔edgeSecondSupport Z=edgeSecondSupport X := by
    rw [←sum]
    exact bJoin.symm
  have ad := Submodule.finrank_sup_add_finrank_inf_eq (edgeFirstSupport Y) (edgeFirstSupport Z)
  rw [aj,hYa] at ad
  have bd := Submodule.finrank_sup_add_finrank_inf_eq (edgeSecondSupport Y) (edgeSecondSupport Z)
  rw [bj] at bd
  obtain ⟨loc,upper⟩ := literal_ppt_edge_marginal_rank_cap Z z zp he
  change Module.finrank ℂ (edgeSecondSupport Z)≤Module.finrank ℂ (LinearMap.range Z.mulVecLin) at loc
  change Module.finrank ℂ (edgeFirstSupport Z)≤
    3*(Module.finrank ℂ (LinearMap.range Z.mulVecLin)-Module.finrank ℂ (edgeSecondSupport Z)) at upper
  have budget : Module.finrank ℂ (edgeSecondSupport Y)+1+Module.finrank ℂ (LinearMap.range Z.mulVecLin)
      = Module.finrank ℂ (edgeSecondSupport X)+(d+1) := by rwa [hYr,hR] at rankAdd
  obtain ⟨eqA,eqB,eqR⟩ := saturated_edge_summand_remainder_rank_is_sharp
    (Module.finrank ℂ (edgeFirstSupport X)) (Module.finrank ℂ (edgeSecondSupport X))
    d (Module.finrank ℂ (edgeSecondSupport Y)) (Module.finrank ℂ (edgeFirstSupport Z))
    (Module.finrank ℂ (edgeSecondSupport Z)) (Module.finrank ℂ (LinearMap.range Z.mulVecLin))
    hA budget (by omega) (by omega) loc upper
  have A0 : Module.finrank ℂ (edgeFirstSupport Y⊓edgeFirstSupport Z : Submodule ℂ (I→ℂ))=0 := by omega
  have B0 : Module.finrank ℂ (edgeSecondSupport Y⊓edgeSecondSupport Z : Submodule ℂ (J→ℂ))=0 := by omega
  exact ⟨he,aj,bj,disjoint_iff.mpr (Submodule.finrank_eq_zero.mp A0),
    disjoint_iff.mpr (Submodule.finrank_eq_zero.mp B0),eqA,eqR⟩

#print axioms actual_edge_peel_relative_complements_and_residual_saturation
end PPTRank
