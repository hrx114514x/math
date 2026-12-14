import Suite.RankV10EdgeRetainedGramCongruence
import Suite.RankV10EdgeArbitraryLocalSupportCap
namespace PPTRank
open LeanSuite.GlueV10 TilesEdge
open scoped Matrix ComplexOrder Kronecker InnerProductSpace BigOperators
set_option maxHeartbeats 1400000
private theorem deflated_actual_edge_box
    {I J A₀ B₀ E E' : Type} [Fintype I] [Fintype J]
    [AddCommGroup A₀] [Module ℂ A₀] [FiniteDimensional ℂ A₀]
    [AddCommGroup B₀] [Module ℂ B₀] [FiniteDimensional ℂ B₀]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A₀→ₗ[ℂ]B₀→ₗ[ℂ]E) (Cp : A₀→B₀→ₗ[ℂ]E')
    (gc : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (a : Basis I ℂ A₀) (b : Basis J ℂ B₀)
    (X : Matrix (I×J) (I×J) ℂ)
    (hG : X=actualGramMatrix (fun p : I×J => C (a p.1) (b p.2)))
    (edge : LiteralPPTEdge (I:=I) (J:=J) X) :
    ∃ (m n : ℕ) (Y : Matrix (Fin m×Fin n) (Fin m×Fin n) ℂ)
      (L : Matrix I (Fin m) ℂ) (R : Matrix J (Fin n) ℂ)
      (Li : Matrix (Fin m) I ℂ) (Ri : Matrix (Fin n) J ℂ),
      Li*L=1 ∧ Ri*R=1 ∧ X=localCongr L R Y ∧
      Y.PosSemidef ∧ (partialFirst Y).PosSemidef ∧ LiteralPPTEdge (I:=Fin m) (J:=Fin n) Y ∧
      LinearMap.range (firstMarginal Y).mulVecLin=⊤ ∧
      LinearMap.range (secondMarginal Y).mulVecLin=⊤ ∧
      Module.finrank ℂ (LinearMap.range (firstMarginal X).mulVecLin)=m ∧
      Module.finrank ℂ (LinearMap.range (secondMarginal X).mulVecLin)=n ∧
      Module.finrank ℂ (LinearMap.range X.mulVecLin)=Module.finrank ℂ (LinearMap.range Y.mulVecLin) := by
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
  let m := Module.finrank ℂ A
  let n := Module.finrank ℂ B
  let u := Module.finBasis ℂ A
  let v := Module.finBasis ℂ B
  let Y := actualGramMatrix (fun ij : Fin m×Fin n => D (u ij.1) (v ij.2))
  have hG' : X=actualGramMatrix (fun ij : I×J => D (p (a ij.1)) (q (b ij.2))) := by
    rw [hG]
    exact congrArg actualGramMatrix (funext fun (i : I×J) => cFun (a i.1) (b i.2))
  obtain ⟨L,R,Li,Ri,hL,hR,hBody⟩ := retained_gram_is_local_injective_congruence
    a b u v p q A.subtype B.subtype
    (fun x => Submodule.linearProjOfIsCompl_apply_left hA.symm x)
    (fun y => Submodule.linearProjOfIsCompl_apply_left hB.symm y) D
  have hXY : X=localCongr L R Y := hG'.trans hBody
  have yP : Y.PosSemidef := actualGramMatrix_psd _
  have yPT : (partialFirst Y).PosSemidef := by
    have e : partialFirst Y = actualGramMatrix (fun ij : Fin m×Fin n => Dp (u ij.1) (v ij.2)) := by
      ext i j
      exact (gd (u i.1) (u j.1) (v i.2) (v j.2)).symm
    rw [e]
    exact actualGramMatrix_psd _
  have yEdge := literal_edge_reflects_through_local_injection L R Li Ri hL hR Y (hXY ▸ edge)
  have ra := retained_gram_first_marginal_exact_local_rank a b p q pa qb D fA
  have rb := retained_gram_second_marginal_exact_local_rank a b p q pa qb D fB
  rw [←hG'] at ra rb
  have ya := retained_gram_first_marginal_exact_local_rank u v LinearMap.id LinearMap.id
    Function.surjective_id Function.surjective_id D fA
  have yb := retained_gram_second_marginal_exact_local_rank u v LinearMap.id LinearMap.id
    Function.surjective_id Function.surjective_id D fB
  have yaf : LinearMap.range (firstMarginal Y).mulVecLin=⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using ya
  have ybf : LinearMap.range (secondMarginal Y).mulVecLin=⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using yb
  have hr : Module.finrank ℂ (LinearMap.range X.mulVecLin)=Module.finrank ℂ (LinearMap.range Y.mulVecLin) := by
    change X.rank=Y.rank
    rw [hXY]
    exact localCongr_rank _ _ _ _ hL hR _
  exact ⟨m,n,Y,L,R,Li,Ri,hL,hR,hXY,yP,yPT,yEdge,yaf,ybf,ra,rb,hr⟩

set_option maxHeartbeats 5000000 in
/-- Restrict an arbitrary literal PPT edge matrix to its actual local supports,
with literal rectangular embeddings/retractions for both local factors. -/
theorem literal_ppt_edge_deflated_actual_box
    {I J : Type} [Fintype I] [Fintype J] (X : Matrix (I×J) (I×J) ℂ)
    (hp : X.PosSemidef) (hpp : (partialFirst X).PosSemidef)
    (edge : LiteralPPTEdge (I:=I) (J:=J) X) :
    ∃ (m n : ℕ) (Y : Matrix (Fin m×Fin n) (Fin m×Fin n) ℂ)
      (L : Matrix I (Fin m) ℂ) (R : Matrix J (Fin n) ℂ)
      (Li : Matrix (Fin m) I ℂ) (Ri : Matrix (Fin n) J ℂ),
      Li*L=1 ∧ Ri*R=1 ∧ X=localCongr L R Y ∧
      Y.PosSemidef ∧ (partialFirst Y).PosSemidef ∧ LiteralPPTEdge (I:=Fin m) (J:=Fin n) Y ∧
      LinearMap.range (firstMarginal Y).mulVecLin=⊤ ∧
      LinearMap.range (secondMarginal Y).mulVecLin=⊤ ∧
      Module.finrank ℂ (LinearMap.range (firstMarginal X).mulVecLin)=m ∧
      Module.finrank ℂ (LinearMap.range (secondMarginal X).mulVecLin)=n ∧
      Module.finrank ℂ (LinearMap.range X.mulVecLin)=Module.finrank ℂ (LinearMap.range Y.mulVecLin) := by
  classical
  obtain ⟨M,Mp,hM,hMp,g⟩ := ppt_has_crossed_columns X hp hpp
  let E := Submodule.span ℂ (Set.range (euclideanColumn M))
  let Ep := Submodule.span ℂ (Set.range (euclideanColumn Mp))
  let C := exactSpanFamily (euclideanColumn M)
  let Cp (x : I→ℂ) := exactSpanFamily (euclideanColumn Mp) (fun i => star (x i))
  have gc : CrossGram (fun a b => C a b) (fun a b => Cp a b) := exactSpanFamily_cross _ _ g
  let a := Pi.basisFun ℂ I
  let b := Pi.basisFun ℂ J
  have hG : X=actualGramMatrix (fun p : I×J => C (a p.1) (b p.2)) :=
    exactSpanFamily_actualGram X M hM
  exact @deflated_actual_edge_box I J (I→ℂ) (J→ℂ) E Ep
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    C Cp gc a b X hG edge

#print axioms literal_ppt_edge_deflated_actual_box

end PPTRank
