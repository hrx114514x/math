import Suite.RankV10EdgeLiteralCorePeel
import Suite.RankV10EdgeRetainedLocalRanks
import Suite.RankV10EdgePeeledSummandSupport
import Suite.RankV10LiteralSharpStopWithNullPure
import Suite.RankV10ActualCoreSectionPureFunctional
import Suite.RankV10ActualPureSecondPeelingPacket
namespace PPTRank
open TilesEdge
open scoped InnerProductSpace Matrix ComplexOrder BigOperators
set_option maxHeartbeats 5000000

/-- A true product-free three-first support surplus-one core, with its
actual ordinary peeled pure columns and any null second columns,
already yields a nontrivial PPT summand of the original operator. -/
theorem actual_saturated_edge_with_retained_core_packet_can_peel
    {A B E E' T S₀ I₀ J₀ : Type} [Fintype I₀] [Fintype J₀]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    [NormedAddCommGroup T] [NormedSpace ℂ T] [FiniteDimensional ℂ T]
    [NormedAddCommGroup S₀] [InnerProductSpace ℂ S₀] [FiniteDimensional ℂ S₀]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→ₛₗ[starRingEnd ℂ] B→ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (U : Submodule ℂ A) (P : ActualPureSecondPeeling (C.comp U.subtype))
    (f : U→ₗ[ℂ] T) (hf : Function.Surjective f)
    (D₀ : T→ₗ[ℂ] P.retained→ₗ[ℂ] S₀) (j : S₀→ₗᵢ[ℂ] E)
    (hD : ∀ u : U,∀ b : P.retained,j (D₀ (f u) b)=C u b)
    (fullT : ∀ a,(∀ b,D₀ a b=0)→a=0) (fullQ : ∀ b,(∀ a,D₀ a b=0)→b=0)
    (t : Basis (Fin 3) ℂ T)
    (a : Basis I₀ ℂ A) (b : Basis J₀ ℂ B) (X : Matrix (I₀×J₀) (I₀×J₀) ℂ)
    (hX : X=actualGramMatrix (fun p : I₀×J₀ => C (a p.1) (b p.2)))
    (fullGram : Submodule.span ℂ (Set.range (fun p : I₀×J₀ => C (a p.1) (b p.2)))=⊤)
    (d : ℕ) (ha : Fintype.card I₀=3*(d+1))
    (edge : LiteralPPTEdge (I:=I₀) (J:=J₀) X)
    (aF : LinearMap.range (firstMarginal X).mulVecLin=⊤)
    (bF : LinearMap.range (secondMarginal X).mulVecLin=⊤)
    (xRank : Module.finrank ℂ (LinearMap.range X.mulVecLin)=Fintype.card J₀+(d+1))
    (M : Matrix (Fin 3×Fin (Module.finrank ℂ P.retained)) (Fin 3×Fin (Module.finrank ℂ P.retained)) ℂ)
    (hM : M=actualGramMatrix (fun p : Fin 3×Fin (Module.finrank ℂ P.retained) =>
      D₀ (t p.1) (Module.finBasis ℂ P.retained p.2)))
    (hRank : Module.finrank ℂ (LinearMap.range M.mulVecLin)=Module.finrank ℂ P.retained+1)
    (free : ∀ x : Fin 3→ℂ,∀ y : Fin (Module.finrank ℂ P.retained)→ℂ,
      (fun p : Fin 3×Fin (Module.finrank ℂ P.retained) => x p.1*y p.2)≠0 →
      (fun p : Fin 3×Fin (Module.finrank ℂ P.retained) => x p.1*y p.2)∉LinearMap.range M.mulVecLin) :
    ∃ (O H : Submodule ℂ A) (hH : IsCompl O H), Module.finrank ℂ O=3 ∧
      let L := O.subtype.comp (O.linearProjOfIsCompl H hH)
      let Bq := P.retained.subtype.comp P.project
      let Y := actualGramMatrix (fun p : I₀×J₀ => C (L (a p.1)) (Bq (b p.2)))
      let Z := actualGramMatrix (fun p : I₀×J₀ =>
        C (a p.1) (b p.2) - C (L (a p.1)) (Bq (b p.2)))
      Y+Z=X ∧ Y.PosSemidef ∧ (partialFirst Y).PosSemidef ∧
        Z.PosSemidef ∧ (partialFirst Z).PosSemidef ∧ 
        Module.finrank ℂ (LinearMap.range Y.mulVecLin)=Module.finrank ℂ P.retained+1 ∧
        Module.finrank ℂ (LinearMap.range Y.mulVecLin)+Module.finrank ℂ (LinearMap.range Z.mulVecLin)=
          Module.finrank ℂ (LinearMap.range X.mulVecLin) ∧
        Module.finrank ℂ (LinearMap.range (firstMarginal Y).mulVecLin)=3 ∧
        Module.finrank ℂ (LinearMap.range (secondMarginal Y).mulVecLin)=Module.finrank ℂ P.retained ∧
        LiteralPPTEdge (I:=I₀) (J:=J₀) Z ∧
        IsCompl (LinearMap.range (firstMarginal Y).mulVecLin) (LinearMap.range (firstMarginal Z).mulVecLin) ∧
        IsCompl (LinearMap.range (secondMarginal Y).mulVecLin) (LinearMap.range (secondMarginal Z).mulVecLin) ∧
        Module.finrank ℂ (LinearMap.range (firstMarginal Z).mulVecLin)=3*d ∧
        Module.finrank ℂ (LinearMap.range (secondMarginal Z).mulVecLin)=Fintype.card J₀-Module.finrank ℂ P.retained ∧
        Module.finrank ℂ (LinearMap.range Z.mulVecLin)=Module.finrank ℂ (LinearMap.range (secondMarginal Z).mulVecLin)+d := by
  classical
  have hT : Module.finrank ℂ T=3 := by rw [Module.finrank_eq_card_basis t,Fintype.card_fin]
  obtain ⟨s,hs,hseen⟩ := actual_retained_core_has_section_seeing_all_pure_functionals
    f hf (by omega) P.func P.func_ne_zero
  let i := U.subtype.comp s
  have hi : Function.Injective i := by
    intro x y hh
    have H : s x=s y := Subtype.ext hh
    simpa only [hs] using congrArg f H
  let O := LinearMap.range i
  let eT : T≃ₗ[ℂ] O := LinearEquiv.ofInjective i hi
  let e : Basis (Fin 3) ℂ O := t.map eT
  let Q := P.retained
  let q : B→ₗ[ℂ] Q := P.project
  let qB := Module.finBasis ℂ Q
  have coeOs (u : O) : (u:A)=s (eT.symm u) := by
    change (u:A)=((eT (eT.symm u)):A)
    rw [eT.apply_symm_apply]
  have fig (u : O) (z : Q) : C u z=j (D₀ (eT.symm u) z) := by
    rw [coeOs,←hD,hs]
  have nz : ∃ (u : O) (q : Q),C u q≠0 := by
    have he0 : e 0≠0 := e.ne_zero 0
    by_contra! H
    have h := fullT (eT.symm (e 0)) (fun z => by
      have h0 := H (e 0) z
      rw [fig] at h0
      exact j.injective (h0.trans (map_zero j).symm))
    exact he0 (eT.symm.injective (h.trans (map_zero eT.symm).symm))
  letI : Nontrivial Q := by
    obtain ⟨u,z,hz⟩ := nz
    exact nontrivial_of_ne z 0 (fun H => hz (by rw [H,Submodule.coe_zero,map_zero]))
  let ν (b : B) := b-(q b:B)-∑ k,P.coord k b • P.column k
  have split (b : B) : b=(q b:B)+ν b+∑ k,P.coord k b • P.column k := by
    dsimp [ν]
    abel
  have null (u : O) (b : B) : C u (ν b)=0 := by
    dsimp [ν,q]
    rw [coeOs,map_sub,map_sub,map_sum]
    simp only [map_smul]
    have H : C (s (eT.symm u)) b=C (s (eT.symm u)) (P.project b)+
        ∑ k,P.coord k b • C (s (eT.symm u)) (P.column k) := P.actual_expansion _ _
    rw [H,add_sub_cancel_left,sub_self]
  let l (k : P.index) : O→ₗ[ℂ] ℂ := (P.func k).comp (s.comp eT.symm.toLinearMap)
  have hl (k : P.index) : l k≠0 := by
    intro H
    apply hseen k
    ext x
    have H' := DFunLike.congr_fun H (eT x)
    change P.func k (s (eT.symm (eT x)))=0 at H'
    simpa using H'
  have pure (u : O) (k : P.index) : C u (P.column k)=l k u • P.gram k := by
    rw [coeOs]
    exact P.actual_pure _ _
  have hFact (k : P.index) : ∃ v : E',∀ u : O,Cp u (P.column k)=star (l k u) • v := by
    have hsurj := Module.Dual.range_eq_top_of_ne_zero (hl k)
    obtain ⟨u,hU⟩ : (1:ℂ) ∈ LinearMap.range (l k) := hsurj.symm ▸ Submodule.mem_top
    refine ⟨Cp u (P.column k),?_⟩
    intro x
    have hZ : C ((x:A)-l k x • (u:A)) (P.column k)=0 := by
      rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,pure x,pure u,hU,one_smul,sub_self]
    have HP := (paired_zeros g _ _).mp hZ
    rw [map_sub,map_smulₛₗ,LinearMap.sub_apply,LinearMap.smul_apply,sub_eq_zero] at HP
    exact HP
  choose vp purep using hFact
  let S := Submodule.span ℂ (Set.range (fun p : Fin 3×Fin (Module.finrank ℂ Q) => C (e p.1) (qB p.2)))
  let Sp := Submodule.span ℂ (Set.range (fun p : Fin 3×Fin (Module.finrank ℂ Q) => Cp (e p.1) (qB p.2)))
  let Cq : O→ₗ[ℂ] Q→ₗ[ℂ] E := (LinearMap.domRestrict' Q).comp (C.comp O.subtype)
  let Cpq : O→ₛₗ[starRingEnd ℂ] Q→ₗ[ℂ] E' :=
    (LinearMap.domRestrict' Q).comp (Cp.comp O.subtype)
  have hS (u : O) (z : Q) : Cq u z∈S := by
    rw [←e.sum_repr u,←qB.sum_repr z]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨(k,l),rfl⟩))
  have hSp (u : O) (z : Q) : Cpq u z∈Sp := by
    rw [←e.sum_repr u,←qB.sum_repr z]
    simp only [map_sum,map_smulₛₗ,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨(k,l),rfl⟩))
  let D : O→ₗ[ℂ] Q→ₗ[ℂ] S :=
    (LinearMap.llcomp ℂ _ _ _ S.orthogonalProjection.toLinearMap).comp Cq
  let Dp : O→ₛₗ[starRingEnd ℂ] Q→ₗ[ℂ] Sp :=
    (LinearMap.llcomp ℂ _ _ _ Sp.orthogonalProjection.toLinearMap).comp Cpq
  have hOld (u : O) (z : Q) : (D u z:E)=C u z ∧ (Dp u z:E')=Cp u z := by
    constructor
    · exact Submodule.orthogonalProjection_eq_self_iff.mpr (hS u z)
    · exact Submodule.orthogonalProjection_eq_self_iff.mpr (hSp u z)
  have h1 (u : O) (H : ∀ z,D u z=0) : u=0 := by
    apply eT.symm.injective
    rw [map_zero]
    apply fullT
    intro z
    apply j.injective
    rw [←fig,←(hOld u z).1,H,Submodule.coe_zero,map_zero]
  have h2 (z : Q) (H : ∀ u,D u z=0) : z=0 := by
    apply fullQ
    intro t'
    apply j.injective
    have H' := fig (eT t') z
    rw [eT.symm_apply_apply,←(hOld _ _).1,H,Submodule.coe_zero] at H'
    rw [←H',map_zero]
  have hSpanD : Submodule.span ℂ (Set.range (fun p : Fin 3×Fin (Module.finrank ℂ Q) =>
      D (e p.1) (qB p.2)))=⊤ := by
    apply Submodule.map_injective_of_injective S.subtype_injective
    rw [Submodule.map_top,Submodule.range_subtype,Submodule.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨_,⟨p,rfl⟩,rfl⟩
      exact ⟨p,(hOld _ _).1.symm⟩
    · rintro ⟨p,rfl⟩
      exact ⟨_,⟨p,rfl⟩,(hOld _ _).1⟩
  have hSpanDp : Submodule.span ℂ (Set.range (fun p : Fin 3×Fin (Module.finrank ℂ Q) =>
      Dp (e p.1) (qB p.2)))=⊤ := by
    apply Submodule.map_injective_of_injective Sp.subtype_injective
    rw [Submodule.map_top,Submodule.range_subtype,Submodule.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨_,⟨p,rfl⟩,rfl⟩
      exact ⟨p,(hOld _ _).2.symm⟩
    · rintro ⟨p,rfl⟩
      exact ⟨_,⟨p,rfl⟩,(hOld _ _).2⟩
  have hM' : M=actualGramMatrix (fun p : Fin 3×Fin (Module.finrank ℂ Q) =>
      D (e p.1) (qB p.2)) := by
    rw [hM]
    ext p p'
    change ⟪D₀ (t p.1) (qB p.2),D₀ (t p'.1) (qB p'.2)⟫_ℂ=
      ⟪(D (e p.1) (qB p.2):E),(D (e p'.1) (qB p'.2):E)⟫_ℂ
    rw [(hOld _ _).1,(hOld _ _).1,fig,fig]
    simp only [e,Basis.map_apply,eT.symm_apply_apply]
    exact (j.inner_map_map _ _).symm
  have hO : Module.finrank ℂ O=3 := by rw [←eT.finrank_eq,hT]
  obtain ⟨H,hH,hh⟩ := literal_surplus_one_three_row_core_with_null_pure_ppt_peel C Cp g
    O Q q P.project_id ν hO e qB X a b hX fullGram
    P.column (fun k b => P.coord k b) split null l hl P.gram vp pure (fun u k => purep k u) S Sp rfl rfl D Dp hOld h1 h2
    hSpanD hSpanDp M hM' hRank free
  obtain ⟨sum,y,yp,z,zp,r,add⟩ := hh
  let R := O.linearProjOfIsCompl H hH
  have rS : Function.Surjective R := fun u => ⟨u,Submodule.linearProjOfIsCompl_apply_left hH u⟩
  have qS : Function.Surjective q := fun v => ⟨v,P.project_id v⟩
  have aFull (u : O) (hu : ∀ z,Cq u z=0) : u=0 := by
    apply h1 u
    intro z
    change S.orthogonalProjection (Cq u z)=0
    rw [hu,map_zero]
  have bFull (z : Q) (hz : ∀ u,Cq u z=0) : z=0 := by
    apply h2 z
    intro u
    change S.orthogonalProjection (Cq u z)=0
    rw [hz,map_zero]
  have ra := retained_gram_first_marginal_exact_local_rank a b R q rS qS Cq aFull
  have rb := retained_gram_second_marginal_exact_local_rank a b R q rS qS Cq bFull
  have K := actual_edge_peeled_summand_complementary_supports X _ _ d sum y yp z zp edge
    ha aF bF xRank (ra.trans hO) (r.trans (congrArg (·+1) rb.symm)) add
  obtain ⟨ez,ac,bc,ar,br,gr⟩ := K
  exact ⟨O,H,hH,hO,sum,y,yp,z,zp,r,add,ra.trans hO,rb,ez,ac,bc,ar,
    br.trans (congrArg (fun q => Fintype.card J₀-q) rb),gr⟩

#print axioms actual_saturated_edge_with_retained_core_packet_can_peel
end PPTRank
