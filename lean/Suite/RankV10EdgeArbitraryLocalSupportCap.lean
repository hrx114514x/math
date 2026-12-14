import Suite.RankV10EdgeRetainedLocalRanks
import Suite.RankV10LiteralMatrixEdgeBoundBase
open scoped Matrix InnerProductSpace ComplexOrder
namespace PPTRank
open TilesEdge
set_option maxHeartbeats 350000

private theorem generic_edge_deflate_cap
    {I J A₀ B₀ E E' : Type} [Fintype I] [Fintype J]
    [AddCommGroup A₀] [Module ℂ A₀] [FiniteDimensional ℂ A₀]
    [AddCommGroup B₀] [Module ℂ B₀] [FiniteDimensional ℂ B₀]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A₀→ₗ[ℂ]B₀→ₗ[ℂ]E) (Cp : A₀→B₀→ₗ[ℂ]E')
    (gc : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (nr : NoMatchedProductRow (fun a b => C a b) (fun a b => Cp a b))
    (a : Basis I ℂ A₀) (b : Basis J ℂ B₀)
    (X : Matrix (I×J) (I×J) ℂ)
    (hG : X=actualGramMatrix (fun p : I×J => C (a p.1) (b p.2)))
    (span_full : Submodule.span ℂ (Set.range (fun p : I×J => C (a p.1) (b p.2)))=⊤) :
    let r := Module.finrank ℂ (LinearMap.range X.mulVecLin)
    let a := Module.finrank ℂ (LinearMap.range (firstMarginal X).mulVecLin)
    let b := Module.finrank ℂ (LinearMap.range (secondMarginal X).mulVecLin)
    b ≤ r ∧ a ≤ 3*(r-b) := by
  classical
  let KA := LinearMap.ker C
  let KB := LinearMap.ker C.flip
  obtain ⟨A,hA⟩ := Submodule.exists_isCompl KA
  obtain ⟨B,hB⟩ := Submodule.exists_isCompl KB
  let p := A.linearProjOfIsCompl KA hA.symm
  let q := B.linearProjOfIsCompl KB hB.symm
  let D : A→ₗ[ℂ]B→ₗ[ℂ]E := (LinearMap.domRestrict' B).comp (C.comp A.subtype)
  let Dp (u : A) : B→ₗ[ℂ]E' := (Cp u).comp B.subtype
  have gd : CrossGram (fun u v => D u v) (fun u v => Dp u v) := fun u w v z => gc u w v z
  have pa : Function.Surjective p := fun u =>
    ⟨u,Submodule.linearProjOfIsCompl_apply_left hA.symm u⟩
  have qb : Function.Surjective q := fun v =>
    ⟨v,Submodule.linearProjOfIsCompl_apply_left hB.symm v⟩
  have za (u : A₀) : C (u-(p u : A₀))=0 := by
    have e := Submodule.linear_proj_add_linearProjOfIsCompl_eq_self hA.symm u
    have hh : u-(p u : A₀)=(KA.linearProjOfIsCompl A hA u : A₀) := by
      rw [sub_eq_iff_eq_add,add_comm]
      exact e.symm
    rw [hh]
    exact (KA.linearProjOfIsCompl A hA u).property
  have zb (v : B₀) : C.flip (v-(q v : B₀))=0 := by
    have e := Submodule.linear_proj_add_linearProjOfIsCompl_eq_self hB.symm v
    have hh : v-(q v : B₀)=(KB.linearProjOfIsCompl B hB v : B₀) := by
      rw [sub_eq_iff_eq_add,add_comm]
      exact e.symm
    rw [hh]
    exact (KB.linearProjOfIsCompl B hB v).property
  have cFun (u : A₀) (v : B₀) : C u v=D (p u) (q v) := by
    have h1 : C (u-(p u : A₀)) v=0 := DFunLike.congr_fun (za u) v
    have h2 : C (p u) (v-(q v : B₀))=0 := DFunLike.congr_fun (zb v) (p u : A₀)
    rw [map_sub,LinearMap.sub_apply,sub_eq_zero] at h1
    rw [map_sub,sub_eq_zero] at h2
    exact h1.trans h2
  have cpFun (u : A₀) (v : B₀) : Cp u v=Dp (p u) (q v) := by
    obtain ⟨subp,_⟩ := primed_sub_and_conj_smul_of_crossgram C (fun x y => Cp x y) gc
    have h1 := (paired_zeros gc (u-(p u : A₀)) v).mp (by rw [za,LinearMap.zero_apply])
    have h2 := (paired_zeros gc (p u : A₀) (v-(q v : B₀))).mp (DFunLike.congr_fun (zb v) (p u : A₀))
    change Cp (u-(p u : A₀)) v=0 at h1
    change Cp (p u : A₀) (v-(q v : B₀))=0 at h2
    rw [subp,sub_eq_zero] at h1
    rw [map_sub,sub_eq_zero] at h2
    exact h1.trans h2
  have fA (u : A) (h : ∀ v,D u v=0) : u=0 := by
    apply Subtype.ext
    have K : (u:A₀)∈KA := by
      change C (u:A₀)=0
      apply LinearMap.ext
      intro v
      rw [LinearMap.zero_apply,cFun,Submodule.linearProjOfIsCompl_apply_left]
      exact h _
    exact (Submodule.disjoint_def.mp hA.disjoint) _ K u.property
  have fB (v : B) (h : ∀ u,D u v=0) : v=0 := by
    apply Subtype.ext
    have K : (v:B₀)∈KB := by
      change C.flip (v:B₀)=0
      apply LinearMap.ext
      intro u
      rw [LinearMap.zero_apply,LinearMap.flip_apply,cFun,Submodule.linearProjOfIsCompl_apply_left]
      exact h _
    exact (Submodule.disjoint_def.mp hB.disjoint) _ K v.property
  have nd : NoMatchedProductRow (fun u v => D u v) (fun u v => Dp u v) := by
    intro e ep l k he hep nz hx hy
    refine nr e ep (l.comp p) (k.comp q) he hep ?_ ?_ ?_
    · obtain ⟨u,v,uv⟩ := nz
      obtain ⟨u',hu⟩ := pa u
      obtain ⟨v',hv⟩ := qb v
      exact ⟨u',v',by simpa only [LinearMap.comp_apply,hu,hv] using uv⟩
    · intro u v
      change ⟪e,C u v⟫_ℂ=l (p u)*k (q v)
      rw [cFun]
      exact hx (p u) (q v)
    · intro u v
      change ⟪ep,Cp u v⟫_ℂ=star (l (p u))*k (q v)
      rw [cpFun]
      exact hy (p u) (q v)
  have hXrank : Module.finrank ℂ (LinearMap.range X.mulVecLin)=Module.finrank ℂ E := by
    rw [hG,matrix_gram_range_finrank_eq_column_span,span_full]
    exact finrank_top _ _
  have hG' : X=actualGramMatrix (fun ij : I×J => D (p (a ij.1)) (q (b ij.2))) := by
    rw [hG]
    exact congrArg actualGramMatrix (funext fun (i : I×J) => cFun (a i.1) (b i.2))
  have rA := retained_gram_first_marginal_exact_local_rank a b p q pa qb D fA
  have rB := retained_gram_second_marginal_exact_local_rank a b p q pa qb D fB
  rw [←hG'] at rA rB
  obtain ⟨u,hi⟩ := exists_injective_ppt_slice D (fun u v => Dp u v) gd fB
  have bE : Module.finrank ℂ B≤Module.finrank ℂ E :=
    (LinearMap.finrank_range_of_inj hi).symm.le.trans (Submodule.finrank_le _)
  have cap := row_exclusion_first_dimension_le_three_surplus D Dp gd fA fB nd
    (Module.finrank ℂ E-Module.finrank ℂ B) (by omega)
  change Module.finrank ℂ (LinearMap.range (secondMarginal X).mulVecLin)≤_ ∧ _
  rw [rA,rB,hXrank]
  exact ⟨bE,cap⟩

set_option maxHeartbeats 4000000 in
/-- Arbitrary ambient dimensions, including null local directions:
the edge bound holds for the ranks of the actual two marginal matrices. -/
theorem literal_ppt_edge_marginal_rank_cap
    {I J : Type} [Fintype I] [Fintype J] (X : Matrix (I×J) (I×J) ℂ)
    (hX : X.PosSemidef) (hPX : (partialFirst X).PosSemidef)
    (edge : LiteralPPTEdge (I:=I) (J:=J) X) :
    let r := Module.finrank ℂ (LinearMap.range X.mulVecLin)
    let a := Module.finrank ℂ (LinearMap.range (firstMarginal X).mulVecLin)
    let b := Module.finrank ℂ (LinearMap.range (secondMarginal X).mulVecLin)
    b ≤ r ∧ a ≤ 3*(r-b) := by
  classical
  obtain ⟨M,Mp,hM,hMp,g⟩ := ppt_has_crossed_columns X hX hPX
  let E := Submodule.span ℂ (Set.range (euclideanColumn M))
  let C := exactSpanFamily (euclideanColumn M)
  let Cp (x : I→ℂ) := exactSpanFamily (euclideanColumn Mp) (fun i => star (x i))
  have gc : CrossGram (fun a b => C a b) (fun a b => Cp a b) := exactSpanFamily_cross _ _ g
  let a := Pi.basisFun ℂ I
  let b := Pi.basisFun ℂ J
  have hG : X=actualGramMatrix (fun p : I×J => C (a p.1) (b p.2)) :=
    exactSpanFamily_actualGram X M hM
  have nr : NoMatchedProductRow (fun u v => C u v) (fun u v => Cp u v) :=
    @literal_ppt_edge_excludes_matched_product_rows (I→ℂ) (J→ℂ)
      (Submodule.span ℂ (Set.range (euclideanColumn M)))
      (Submodule.span ℂ (Set.range (euclideanColumn Mp))) I J
      inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance inferInstance
      C Cp gc a b X hG edge
  have spanFull := exact_span_family_basis_spans (euclideanColumn M)
  exact @generic_edge_deflate_cap I J (I→ℂ) (J→ℂ) E
    (Submodule.span ℂ (Set.range (euclideanColumn Mp)))
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    C Cp gc nr a b X hG spanFull
#print axioms literal_ppt_edge_marginal_rank_cap
end PPTRank
