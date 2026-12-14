import Suite.RankV10EdgeActualMarginalSupports
import Mathlib.Algebra.BigOperators.Fin
namespace PPTRank
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 2500000

noncomputable def edgeFirstSupport {I J : Type*} [Fintype I] [Fintype J]
    (X : Matrix (I×J) (I×J) ℂ) : Submodule ℂ (I→ℂ) :=
  LinearMap.range (TilesEdge.firstMarginal X).mulVecLin

noncomputable def edgeSecondSupport {I J : Type*} [Fintype I] [Fintype J]
    (X : Matrix (I×J) (I×J) ℂ) : Submodule ℂ (J→ℂ) :=
  LinearMap.range (TilesEdge.secondMarginal X).mulVecLin

def EdgeLiteralProductFree {I J : Type*} [Fintype I] [Fintype J]
    (X : Matrix (I×J) (I×J) ℂ) : Prop :=
  ∀ (a : I→ℂ) (b : J→ℂ),(fun p : I×J=>a p.1*b p.2)≠0 →
    (fun p : I×J=>a p.1*b p.2)∉LinearMap.range X.mulVecLin

/-- The d=0 residual really is the zero matrix; one cannot stop the
induction merely with a compression of local rank zero. -/
theorem actual_zero_first_marginal_dimension_of_psd_forces_zero
    {I J : Type*} [Fintype I] [Fintype J]
    (X : Matrix (I×J) (I×J) ℂ) (hX : X.PosSemidef)
    (h0 : Module.finrank ℂ (edgeFirstSupport X)=0) : X=0 := by
  classical
  have hA : (TilesEdge.firstMarginal X).mulVecLin=0 :=
    LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h0)
  have diag (p : I×J) :
      star (Pi.single p 1 : I×J→ℂ) ⬝ᵥ (X*ᵥ(Pi.single p 1 : I×J→ℂ))=X p p := by
    simp [Matrix.mulVec,dotProduct,Pi.single_apply]
  have nn (i : I) (j : J) : 0≤X (i,j) (i,j) := by
    rw [←diag]
    exact hX.2 _
  have zero (i : I) (j : J) : X (i,j) (i,j)=0 := by
    have H := congrFun (LinearMap.congr_fun hA (Pi.single i 1)) i
    change ((TilesEdge.firstMarginal X)*ᵥ(Pi.single i 1 : I→ℂ)) i=0 at H
    have h : ∑ j : J,X (i,j) (i,j)=0 := by
      simpa [Matrix.mulVec,dotProduct,Pi.single_apply,TilesEdge.firstMarginal] using H
    exact congrFun ((Fintype.sum_eq_zero_iff_of_nonneg (nn i)).mp h) j
  ext p q
  have H : star (Pi.single q 1 : I×J→ℂ) ⬝ᵥ (X*ᵥ(Pi.single q 1 : I×J→ℂ))=0 :=
    (diag q).trans (zero q.1 q.2)
  have J := (hX.dotProduct_mulVec_zero_iff _).mp H
  have h := congrFun J p
  simpa [Matrix.mulVec,dotProduct,Pi.single_apply] using h

/-- Exact induction from one literal retained peel. Every step
supplies genuine PPT matrices on the same ambient coordinates,
with the actual marginal ranges complementary inside the old
supports. The result keeps these support sums, not just the ranks. -/
theorem actual_edge_iterated_peel_yields_complete_literal_components
    {I J : Type} [Fintype I] [Fintype J]
    (oneStep : ∀ (d : ℕ) (X : Matrix (I×J) (I×J) ℂ),
      X.PosSemidef→(partialFirst X).PosSemidef→LiteralPPTEdge (I:=I) (J:=J) X→
      Module.finrank ℂ (edgeFirstSupport X)=3*(d+1)→
      Module.finrank ℂ (LinearMap.range X.mulVecLin)=Module.finrank ℂ (edgeSecondSupport X)+(d+1)→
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
        Disjoint (edgeSecondSupport Y) (edgeSecondSupport Z)) :
    ∀ (d : ℕ) (X : Matrix (I×J) (I×J) ℂ),
      X.PosSemidef→(partialFirst X).PosSemidef→LiteralPPTEdge (I:=I) (J:=J) X→
      Module.finrank ℂ (edgeFirstSupport X)=3*d → 
      Module.finrank ℂ (LinearMap.range X.mulVecLin)=Module.finrank ℂ (edgeSecondSupport X)+d → 
      ∃ Y : Fin d→Matrix (I×J) (I×J) ℂ,
        (∑ i,Y i)=X ∧
        (∀ i,(Y i).PosSemidef ∧ (partialFirst (Y i)).PosSemidef ∧ EdgeLiteralProductFree (Y i) ∧
          Module.finrank ℂ (edgeFirstSupport (Y i))=3 ∧
          Module.finrank ℂ (LinearMap.range (Y i).mulVecLin)=Module.finrank ℂ (edgeSecondSupport (Y i))+1) ∧
        (⨆ i,edgeFirstSupport (Y i))=edgeFirstSupport X ∧
        (⨆ i,edgeSecondSupport (Y i))=edgeSecondSupport X ∧
        (∑ i,Module.finrank ℂ (edgeFirstSupport (Y i)))=Module.finrank ℂ (edgeFirstSupport X) ∧
        (∑ i,Module.finrank ℂ (edgeSecondSupport (Y i)))=Module.finrank ℂ (edgeSecondSupport X) := by
  classical
  intro d
  induction d with
  | zero =>
    intro X hp hpt he ha hr
    have z : X=0 := actual_zero_first_marginal_dimension_of_psd_forces_zero X hp (by simpa using ha)
    subst X
    have mA : TilesEdge.firstMarginal (0 : Matrix (I×J) (I×J) ℂ)=0 := by
      ext i j
      simp [TilesEdge.firstMarginal]
    have mB : TilesEdge.secondMarginal (0 : Matrix (I×J) (I×J) ℂ)=0 := by
      ext i j
      simp [TilesEdge.secondMarginal]
    have ef : edgeFirstSupport (0 : Matrix (I×J) (I×J) ℂ)=⊥ := by
      unfold edgeFirstSupport
      rw [mA,Matrix.mulVecLin_zero,LinearMap.range_zero]
    have es : edgeSecondSupport (0 : Matrix (I×J) (I×J) ℂ)=⊥ := by
      unfold edgeSecondSupport
      rw [mB,Matrix.mulVecLin_zero,LinearMap.range_zero]
    refine ⟨Fin.elim0,by simp,fun i=>i.elim0,?_,?_,?_,?_⟩
    · rw [ef]
      exact le_antisymm (iSup_le fun i=>i.elim0) bot_le
    · rw [es]
      exact le_antisymm (iSup_le fun i=>i.elim0) bot_le
    · simpa using (Submodule.finrank_eq_zero.mpr ef).symm
    · simpa using (Submodule.finrank_eq_zero.mpr es).symm
  | succ d ih =>
    intro X hp hpt he ha hr
    obtain ⟨H,R,hSum,hpH,hptH,hfree,hHfirst,hHrank,hpR,hptR,hEdgeR,hRfirst,hRrank,
      hf,hs,df,ds⟩ := oneStep d X hp hpt he ha hr
    obtain ⟨Y,hY,hHyp,fs,ss,fd,sd⟩ := ih R hpR hptR hEdgeR hRfirst hRrank
    let S : Fin (d+1)→Matrix (I×J) (I×J) ℂ := Fin.cons H Y
    have iSupCons {W : Type} [CompleteLattice W] (f : Matrix (I×J) (I×J) ℂ→W) :
        (⨆ i : Fin (d+1),f (S i))=f H⊔(⨆ i,f (Y i)) := by
      apply le_antisymm
      · apply iSup_le
        intro i
        refine Fin.cases ?_ (fun j=>?_) i
        · simpa [S] using (le_sup_left : f H≤f H⊔(⨆ i,f (Y i)))
        · simpa [S] using le_trans (le_iSup (fun i=>f (Y i)) j)
            (le_sup_right : (⨆ i,f (Y i))≤f H⊔(⨆ i,f (Y i)))
      · apply sup_le
        · simpa [S] using le_iSup (fun i=>f (S i)) 0
        · apply iSup_le
          intro i
          simpa [S] using le_iSup (fun i=>f (S i)) i.succ
    have fd' := Submodule.finrank_sup_add_finrank_inf_eq (edgeFirstSupport H) (edgeFirstSupport R)
    have sd' := Submodule.finrank_sup_add_finrank_inf_eq (edgeSecondSupport H) (edgeSecondSupport R)
    rw [hf,df.eq_bot,finrank_bot,add_zero] at fd'
    rw [hs,ds.eq_bot,finrank_bot,add_zero] at sd'
    refine ⟨S,?_,?_,?_,?_,?_,?_⟩
    · simp only [S,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,hY,hSum]
    · intro i
      refine Fin.cases ?_ (fun j=>?_) i
      · exact ⟨hpH,hptH,hfree,hHfirst,hHrank⟩
      · exact hHyp j
    · rw [iSupCons (fun X=>edgeFirstSupport X),fs,hf]
    · rw [iSupCons (fun X=>edgeSecondSupport X),ss,hs]
    · rw [Fin.sum_univ_succ]
      change Module.finrank ℂ (edgeFirstSupport H)+(∑ i,Module.finrank ℂ (edgeFirstSupport (Y i)))=_
      rw [fd]
      exact fd'.symm
    · rw [Fin.sum_univ_succ]
      change Module.finrank ℂ (edgeSecondSupport H)+(∑ i,Module.finrank ℂ (edgeSecondSupport (Y i)))=_
      rw [sd]
      exact sd'.symm

#print axioms actual_zero_first_marginal_dimension_of_psd_forces_zero
#print axioms actual_edge_iterated_peel_yields_complete_literal_components
end PPTRank
