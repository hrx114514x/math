import Suite.RankV10ActualEdgeLocalCongruenceMarginalInclusion
import Suite.RankV10EdgeDeflatedBox
namespace PPTRank
open LeanSuite.GlueV10
open scoped Matrix BigOperators ComplexOrder Kronecker
set_option maxHeartbeats 3500000

theorem actual_literal_product_free_reflects_from_a_local_embedding
    {A B I J : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
    [DecidableEq A] [DecidableEq B] [DecidableEq I] [DecidableEq J]
    (D : Matrix (I×J) (I×J) ℂ)
    (L : Matrix A I ℂ) (R : Matrix B J ℂ) (Li : Matrix I A ℂ) (Ri : Matrix J B ℂ)
    (hL : Li*L=1) (hR : Ri*R=1)
    (free : EdgeLiteralProductFree (localCongr L R D)) : EdgeLiteralProductFree D := by
  classical
  intro a b hn hr
  change tensorVec a b≠0 at hn
  change tensorVec a b∈LinearMap.range D.mulVecLin at hr
  have H := localCongr_product_range L R Li Ri hL hR D hr
  rw [kron_on_product] at H
  have nz : tensorVec (L*ᵥa) (R*ᵥb)≠0 := by
    rw [←kron_on_product]
    intro h
    have eq : (Li⊗ₖRi)*ᵥ((L⊗ₖR)*ᵥtensorVec a b)=tensorVec a b := by
      rw [Matrix.mulVec_mulVec,←Matrix.mul_kronecker_mul,hL,hR,
        Matrix.one_kronecker_one,Matrix.one_mulVec]
    rw [h,Matrix.mulVec_zero] at eq
    exact hn eq.symm
  exact free (L*ᵥa) (R*ᵥb) nz H

/-- The literal matrix families from the native edge recurrence
are precisely heterogeneous direct sums after a single pair of
invertible local coordinate maps; each summand is deflated using
its actual physical supports, not a common ambient padding. -/
theorem actual_edge_finite_peel_is_literal_direct_sum_after_local_changes
    {A B K : Type} [Fintype A] [Fintype B] [Fintype K]
    (X : Matrix (A×B) (A×B) ℂ)
    (Y : K→Matrix (A×B) (A×B) ℂ) (sum : (∑ k,Y k)=X)
    (blocks : ∀ k,(Y k).PosSemidef ∧ (partialFirst (Y k)).PosSemidef ∧ EdgeLiteralProductFree (Y k) ∧
      Module.finrank ℂ (edgeFirstSupport (Y k))=3 ∧
      Module.finrank ℂ (LinearMap.range (Y k).mulVecLin)=Module.finrank ℂ (edgeSecondSupport (Y k))+1)
    (coverA : (⨆ k,edgeFirstSupport (Y k))=⊤)
    (coverB : (⨆ k,edgeSecondSupport (Y k))=⊤)
    (dimA : (∑ k,Module.finrank ℂ (edgeFirstSupport (Y k)))=Fintype.card A)
    (dimB : (∑ k,Module.finrank ℂ (edgeSecondSupport (Y k)))=Fintype.card B) :
    ∃ (n : K→ℕ) (D : ∀ k, Matrix (Fin 3×Fin (n k)) (Fin 3×Fin (n k)) ℂ)
      (L : Matrix A (Σ k : K,Fin 3) ℂ) (R : Matrix B (Σ k,Fin (n k)) ℂ),
      Function.Bijective L.mulVecLin ∧ Function.Bijective R.mulVecLin ∧
      X=(L⊗ₖR)*actualDependentRectangleBlockSum D*(L⊗ₖR)ᴴ ∧
      ∀ k,(D k).PosSemidef ∧ (partialFirst (D k)).PosSemidef ∧ EdgeLiteralProductFree (D k) ∧
        LinearMap.range (TilesEdge.firstMarginal (D k)).mulVecLin=⊤ ∧
        LinearMap.range (TilesEdge.secondMarginal (D k)).mulVecLin=⊤ ∧
        Module.finrank ℂ (LinearMap.range (D k).mulVecLin)=n k+1 := by
  classical
  have Box (k : K) : ∃ (n : ℕ) (D : Matrix (Fin 3×Fin n) (Fin 3×Fin n) ℂ)
      (L : Matrix A (Fin 3) ℂ) (R : Matrix B (Fin n) ℂ)
      (Li : Matrix (Fin 3) A ℂ) (Ri : Matrix (Fin n) B ℂ),
      Li*L=1 ∧ Ri*R=1 ∧ Y k=localCongr L R D ∧
      D.PosSemidef ∧ (partialFirst D).PosSemidef ∧ EdgeLiteralProductFree D ∧
      LinearMap.range (TilesEdge.firstMarginal D).mulVecLin=⊤ ∧
      LinearMap.range (TilesEdge.secondMarginal D).mulVecLin=⊤ ∧
      Module.finrank ℂ (edgeSecondSupport (Y k))=n ∧
      Module.finrank ℂ (LinearMap.range D.mulVecLin)=n+1 := by
    obtain ⟨hp,hpt,free,rank3,rank1⟩ := blocks k
    have he : LiteralPPTEdge (I:=A) (J:=B) (Y k) := fun x y hn hr=>(free x y hn hr).elim
    obtain ⟨m,n,D,L,R,Li,Ri,hL,hR,congr,dp,dpt,_,fA,fB,ma,mb,rank⟩ :=
      literal_ppt_edge_deflated_actual_box (Y k) hp hpt he
    change Module.finrank ℂ (edgeFirstSupport (Y k))=m at ma
    change Module.finrank ℂ (edgeSecondSupport (Y k))=n at mb
    have eq : m=3 := ma.symm.trans rank3
    clear ma
    subst m
    have free0 : EdgeLiteralProductFree D :=
      actual_literal_product_free_reflects_from_a_local_embedding D L R Li Ri hL hR (by rwa [←congr])
    have hRank : Module.finrank ℂ (LinearMap.range D.mulVecLin)=n+1 := by rw [←rank,rank1,mb]
    exact ⟨n,D,L,R,Li,Ri,hL,hR,congr,dp,dpt,free0,fA,fB,mb,hRank⟩
  choose n D L R Li Ri h using Box
  have eqL (k : K) : Li k*L k=1 := (h k).1
  have eqR (k : K) : Ri k*R k=1 := (h k).2.1
  have lift (k : K) : Y k=(L k⊗ₖR k)*D k*(L k⊗ₖR k)ᴴ := (h k).2.2.1
  have injL (k : K) : Function.Injective (L k).mulVecLin := by
    intro x y e
    have H := congrArg (fun u=>Li k*ᵥu) e
    change Li k*ᵥ(L k*ᵥx)=Li k*ᵥ(L k*ᵥy) at H
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,eqL,Matrix.one_mulVec,Matrix.one_mulVec] at H
    exact H
  have injR (k : K) : Function.Injective (R k).mulVecLin := by
    intro x y e
    have H := congrArg (fun u=>Ri k*ᵥu) e
    change Ri k*ᵥ(R k*ᵥx)=Ri k*ᵥ(R k*ᵥy) at H
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,eqR,Matrix.one_mulVec,Matrix.one_mulVec] at H
    exact H
  have fields (k : K) : (D k).PosSemidef ∧ (partialFirst (D k)).PosSemidef ∧ EdgeLiteralProductFree (D k) ∧
      LinearMap.range (TilesEdge.firstMarginal (D k)).mulVecLin=⊤ ∧
      LinearMap.range (TilesEdge.secondMarginal (D k)).mulVecLin=⊤ ∧
      Module.finrank ℂ (edgeSecondSupport (Y k))=n k ∧
      Module.finrank ℂ (LinearMap.range (D k).mulVecLin)=n k+1 := (h k).2.2.2
  have spt (k : K) : LinearMap.range (L k).mulVecLin=edgeFirstSupport (Y k) ∧
      LinearMap.range (R k).mulVecLin=edgeSecondSupport (Y k) := by
    rw [lift]
    apply actual_local_congruence_marginal_ranges_exact_at_full_retained_ranks
    · exact injL k
    · exact injR k
    · rw [←lift,Fintype.card_fin]
      exact (blocks k).2.2.2.1
    · rw [←lift,Fintype.card_fin]
      exact (fields k).2.2.2.2.2.1
  obtain ⟨l,r,le,re,H⟩ := actual_edge_peel_family_recognizes_one_literal_rectangular_direct_sum
    X Y sum D L R injL injR (fun k=>(spt k).1) (fun k=>(spt k).2)
    coverA coverB dimA dimB lift
  refine ⟨n,D,actualConcatenatedLocalMatrix L,actualConcatenatedLocalMatrix R,?_,?_,H,?_⟩
  · rw [show (actualConcatenatedLocalMatrix L).mulVecLin=(l : _→ₗ[ℂ]_) from
      LinearMap.ext (fun x=>(le x).symm)]
    exact l.bijective
  · rw [show (actualConcatenatedLocalMatrix R).mulVecLin=(r : _→ₗ[ℂ]_) from
      LinearMap.ext (fun x=>(re x).symm)]
    exact r.bijective
  · intro k
    obtain ⟨hp,hpt,hfree,ha,hb,_,hr⟩ := fields k
    exact ⟨hp,hpt,hfree,ha,hb,hr⟩

#print axioms actual_literal_product_free_reflects_from_a_local_embedding
#print axioms actual_edge_finite_peel_is_literal_direct_sum_after_local_changes
end PPTRank
