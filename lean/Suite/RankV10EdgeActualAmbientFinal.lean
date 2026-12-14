import Suite.RankV10EdgeLiteralSaturatedFirstPeel
import Suite.RankV10EdgeLiftActualMarginalRanks
import Suite.RankV10ActualEdgePeelRelativeComplements
open scoped Matrix ComplexOrder BigOperators
namespace PPTRank
open LeanSuite.GlueV10 TilesEdge
set_option maxHeartbeats 2300000

theorem literal_edge_ambient_three_atom_is_product_free
    {I J : Type} [Fintype I] [Fintype J]
    (Y : Matrix (I×J) (I×J) ℂ) (y : Y.PosSemidef) (yp : (partialFirst Y).PosSemidef)
    (ye : LiteralPPTEdge (I:=I) (J:=J) Y)
    (ya : Module.finrank ℂ (edgeFirstSupport Y)=3)
    (yr : Module.finrank ℂ (LinearMap.range Y.mulVecLin)=Module.finrank ℂ (edgeSecondSupport Y)+1) :
    EdgeLiteralProductFree Y := by
  classical
  obtain ⟨m,n,M,L,R,Li,Ri,hL,hR,hM,mp,mt,me,ma,mb,ra,rb,r⟩ :=
    literal_ppt_edge_deflated_actual_box Y y yp ye
  have hm : m=3 := by
    change Module.finrank ℂ (LinearMap.range (firstMarginal Y).mulVecLin)=3 at ya
    exact ra.symm.trans ya
  have hRk : Module.finrank ℂ (LinearMap.range M.mulVecLin)=Fintype.card (Fin n)+1 := by
    change _=Module.finrank ℂ (LinearMap.range (secondMarginal Y).mulVecLin)+1 at yr
    simp only [Fintype.card_fin]
    omega
  have fa (x : Fin m→ℂ) (hx : ∀ y : Fin n→ℂ,M*ᵥ(fun p => x p.1*y p.2)=0) : x=0 :=
    first_full_marginal_excludes_common_product_kernel M ma x hx
  have fb (y : Fin n→ℂ) (hy : ∀ x : Fin m→ℂ,M*ᵥ(fun p => x p.1*y p.2)=0) : y=0 :=
    second_full_marginal_excludes_common_product_kernel M mb y hy
  have free : LiteralProductFree (I:=Fin m) (J:=Fin n) M := by
    intro x y nz
    exact edge_ppt_matrix_saturated_rank_surplus_one_is_product_free M mp mt fa fb me
      (by simp [hm]) hRk x y nz
  rw [hM]
  exact literal_product_free_preserved_by_local_injection L R Li Ri hL hR M free

theorem literal_saturated_edge_actual_arbitrary_ambient_step
    {I J : Type} [Fintype I] [Fintype J]
    (d : ℕ) (X : Matrix (I×J) (I×J) ℂ) (hp : X.PosSemidef) (ht : (partialFirst X).PosSemidef)
    (edge : LiteralPPTEdge (I:=I) (J:=J) X)
    (ha : Module.finrank ℂ (edgeFirstSupport X)=3*(d+1))
    (hr : Module.finrank ℂ (LinearMap.range X.mulVecLin)=Module.finrank ℂ (edgeSecondSupport X)+(d+1)) :
    ∃ Y Z : Matrix (I×J) (I×J) ℂ,
      Y+Z=X ∧ Y.PosSemidef ∧ (partialFirst Y).PosSemidef ∧ EdgeLiteralProductFree Y ∧
      Module.finrank ℂ (edgeFirstSupport Y)=3 ∧
      Module.finrank ℂ (LinearMap.range Y.mulVecLin)=Module.finrank ℂ (edgeSecondSupport Y)+1 ∧
      Z.PosSemidef ∧ (partialFirst Z).PosSemidef ∧ LiteralPPTEdge (I:=I) (J:=J) Z ∧
      Module.finrank ℂ (edgeFirstSupport Z)=3*d ∧
      Module.finrank ℂ (LinearMap.range Z.mulVecLin)=Module.finrank ℂ (edgeSecondSupport Z)+d ∧
      edgeFirstSupport Y⊔edgeFirstSupport Z=edgeFirstSupport X ∧
      edgeSecondSupport Y⊔edgeSecondSupport Z=edgeSecondSupport X ∧
      Disjoint (edgeFirstSupport Y) (edgeFirstSupport Z) ∧
      Disjoint (edgeSecondSupport Y) (edgeSecondSupport Z) := by
  classical
  obtain ⟨m,n,M,L,R,Li,Ri,hL,hR,hM,mp,mt,me,ma,mb,ra,rb,r⟩ :=
    literal_ppt_edge_deflated_actual_box X hp ht edge
  have hA : Fintype.card (Fin m)=3*(d+1) := by
    change Module.finrank ℂ (LinearMap.range (firstMarginal X).mulVecLin)=_ at ha
    simp only [Fintype.card_fin]
    omega
  have hRk : Module.finrank ℂ (LinearMap.range M.mulVecLin)=Fintype.card (Fin n)+(d+1) := by
    change _ = Module.finrank ℂ (LinearMap.range (secondMarginal X).mulVecLin)+_ at hr
    simp only [Fintype.card_fin]
    omega
  obtain ⟨A,B,s,ap,apt,bp,bt,be,a3,aR,compA,compB,b3,bR,add⟩ :=
    literal_saturated_edge_matrix_first_peel M d mp mt hA me ma mb hRk
  have ae : LiteralPPTEdge (I:=Fin m) (J:=Fin n) A :=
    literal_edge_inherited_by_ppt_summand A B ap bp apt bt (by rwa [s])
  let Y := localCongr L R A
  let Z := localCongr L R B
  have sum : Y+Z=X := by rw [hM,←s,localCongr_add]
  have ⟨yp,yt⟩ := localCongr_ppt L R ap apt
  have ⟨zp,zt⟩ := localCongr_ppt L R bp bt
  have ey : LiteralPPTEdge (I:=I) (J:=J) Y :=
    literal_edge_inherited_by_ppt_summand Y Z yp zp yt zt (by rwa [sum])
  have ⟨yA,yB⟩ := injection_of_literal_edge_preserves_actual_marginal_dimensions L R Li Ri hL hR A ap apt ae
  have yR : Module.finrank ℂ (LinearMap.range Y.mulVecLin)=Module.finrank ℂ (LinearMap.range A.mulVecLin) :=
    localCongr_rank L R Li Ri hL hR A
  have zR : Module.finrank ℂ (LinearMap.range Z.mulVecLin)=Module.finrank ℂ (LinearMap.range B.mulVecLin) :=
    localCongr_rank L R Li Ri hL hR B
  have ra3 : Module.finrank ℂ (edgeFirstSupport Y)=3 := yA.trans a3
  have yr1 : Module.finrank ℂ (LinearMap.range Y.mulVecLin)=Module.finrank ℂ (edgeSecondSupport Y)+1 := by
    change _ = Module.finrank ℂ (LinearMap.range (secondMarginal Y).mulVecLin)+1
    rw [yR,yB,aR]
  obtain ⟨ez,cA,cB,dA,dB,bR1,bR2⟩ := actual_edge_peel_relative_complements_and_residual_saturation
    X Y Z d sum yp yt zp zt edge ha hr ra3 yr1 (by rw [yR,zR,r,add])
  exact ⟨Y,Z,sum,yp,yt,literal_edge_ambient_three_atom_is_product_free Y yp yt ey ra3 yr1,
    ra3,yr1,zp,zt,ez,bR1,bR2,cA,cB,dA,dB⟩

theorem literal_edge_saturation_gives_finite_product_free_components
    {I J : Type} [Fintype I] [Fintype J]
    (d : ℕ) (X : Matrix (I×J) (I×J) ℂ)
    (hp : X.PosSemidef) (ht : (partialFirst X).PosSemidef)
    (edge : LiteralPPTEdge (I:=I) (J:=J) X)
    (ha : Module.finrank ℂ (edgeFirstSupport X)=3*d)
    (hr : Module.finrank ℂ (LinearMap.range X.mulVecLin)=Module.finrank ℂ (edgeSecondSupport X)+d) :
    ∃ Y : Fin d→Matrix (I×J) (I×J) ℂ,
      (∑ i,Y i)=X ∧
      (∀ i,(Y i).PosSemidef ∧ (partialFirst (Y i)).PosSemidef ∧ EdgeLiteralProductFree (Y i) ∧
        Module.finrank ℂ (edgeFirstSupport (Y i))=3 ∧
        Module.finrank ℂ (LinearMap.range (Y i).mulVecLin)=Module.finrank ℂ (edgeSecondSupport (Y i))+1) ∧
      (⨆ i,edgeFirstSupport (Y i))=edgeFirstSupport X ∧
      (⨆ i,edgeSecondSupport (Y i))=edgeSecondSupport X ∧
      (∑ i,Module.finrank ℂ (edgeFirstSupport (Y i)))=Module.finrank ℂ (edgeFirstSupport X) ∧
      (∑ i,Module.finrank ℂ (edgeSecondSupport (Y i)))=Module.finrank ℂ (edgeSecondSupport X) :=
  actual_edge_iterated_peel_yields_complete_literal_components
    (I:=I) (J:=J) literal_saturated_edge_actual_arbitrary_ambient_step d X hp ht edge ha hr

#print axioms literal_edge_ambient_three_atom_is_product_free
#print axioms literal_saturated_edge_actual_arbitrary_ambient_step
#print axioms literal_edge_saturation_gives_finite_product_free_components
end PPTRank
