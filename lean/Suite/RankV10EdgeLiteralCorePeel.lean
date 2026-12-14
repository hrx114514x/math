import Suite.RankV10EdgeProductFreeRetainedSplit
import Suite.RankV10EdgeProjectedGramRanks
import Suite.RankV10LiteralFullPrimedRange
import Suite.RankV10LiteralFullAmbient
import Suite.RankV10AmbientBothFirstBlocksAssembly
import Suite.RankV10ProductFreeCoreNullProjection
namespace PPTRank
open scoped Matrix InnerProductSpace ComplexOrder BigOperators Classical
set_option maxHeartbeats 5200000
/-- The geometric three-dimensional, product-free surplus-one sharp
stop. Exclusion of original extremality is a closed implication without
assuming one-sided rigidity, geometric certificates, or product-free
partial transpose. -/
theorem literal_surplus_one_three_row_core_with_null_pure_ppt_peel
    {A B E E' I₀ J₀ L : Type} [Fintype I₀] [Fintype J₀]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→ₛₗ[starRingEnd ℂ] B→ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (O : Submodule ℂ A) (Q : Submodule ℂ B) [Nontrivial Q]
    (q : B→ₗ[ℂ] Q) (hq : ∀ b : Q,q b=b) (ν : B→B)
    (hA : Module.finrank ℂ O=3)
    (e : Basis (Fin 3) ℂ O) (f : Basis (Fin (Module.finrank ℂ Q)) ℂ Q)
    (X : Matrix (I₀×J₀) (I₀×J₀) ℂ) (a : Basis I₀ ℂ A) (b : Basis J₀ ℂ B)
    (hX : X=actualGramMatrix (fun p : I₀×J₀ => C (a p.1) (b p.2)))
    (fullGram : Submodule.span ℂ (Set.range (fun p : I₀×J₀ => C (a p.1) (b p.2)))=⊤)
    [Fintype L] (p : L→B) (c : L→B→ℂ)
    (split : ∀ b : B,b=(q b:B)+ν b+∑ k,c k b • p k)
    (null : ∀ (u : O) b,C u (ν b)=0)
    (l : L→O→ₗ[ℂ] ℂ) (hl : ∀ k,l k≠0) (v : L→E) (vp : L→E')
    (pure : ∀ (u : O) k,C u (p k)=l k u • v k)
    (purep : ∀ (u : O) k,Cp u (p k)=star (l k u) • vp k)
    (S : Submodule ℂ E) (Sp : Submodule ℂ E')
    (hS : S=Submodule.span ℂ (Set.range (fun p : Fin 3×Fin (Module.finrank ℂ Q) => C (e p.1) (f p.2))))
    (hSp : Sp=Submodule.span ℂ (Set.range (fun p : Fin 3×Fin (Module.finrank ℂ Q) => Cp (e p.1) (f p.2))))
    (D : O→ₗ[ℂ] Q→ₗ[ℂ] S) (Dp : O→ₛₗ[starRingEnd ℂ] Q→ₗ[ℂ] Sp)
    (hOld : ∀ (u : O) (q : Q),(D u q:E)=C u q ∧ (Dp u q:E')=Cp u q)
    (fullD₁ : ∀ a,(∀ b,D a b=0)→a=0)
    (fullD₂ : ∀ b,(∀ a,D a b=0)→b=0)
    (spanD : Submodule.span ℂ (Set.range (fun p : Fin 3×Fin (Module.finrank ℂ Q) => D (e p.1) (f p.2)))=⊤)
    (spanDp : Submodule.span ℂ (Set.range (fun p : Fin 3×Fin (Module.finrank ℂ Q) => Dp (e p.1) (f p.2)))=⊤)
    (M : Matrix (Fin 3×Fin (Module.finrank ℂ Q)) (Fin 3×Fin (Module.finrank ℂ Q)) ℂ)
    (hM : M=actualGramMatrix (fun p : Fin 3×Fin (Module.finrank ℂ Q) => D (e p.1) (f p.2)))
    (hRank : Module.finrank ℂ (LinearMap.range M.mulVecLin)=Module.finrank ℂ Q+1)
    (free : ∀ a : Fin 3→ℂ,∀ b : Fin (Module.finrank ℂ Q)→ℂ,
      (fun p : Fin 3×Fin (Module.finrank ℂ Q) => a p.1*b p.2)≠0 →
      (fun p : Fin 3×Fin (Module.finrank ℂ Q) => a p.1*b p.2)∉LinearMap.range M.mulVecLin) :
    ∃ (T : Submodule ℂ A) (hT : IsCompl O T), 
      let P := O.subtype.comp (O.linearProjOfIsCompl T hT)
      let Bq := Q.subtype.comp q
      let Y := actualGramMatrix (fun p : I₀×J₀ => C (P (a p.1)) (Bq (b p.2)))
      let Z := actualGramMatrix (fun p : I₀×J₀ =>
        C (a p.1) (b p.2) - C (P (a p.1)) (Bq (b p.2)))
      Y+Z=X ∧ Y.PosSemidef ∧ (partialFirst Y).PosSemidef ∧
        Z.PosSemidef ∧ (partialFirst Z).PosSemidef ∧ 
        Module.finrank ℂ (LinearMap.range Y.mulVecLin)=Module.finrank ℂ Q+1 ∧
        Module.finrank ℂ (LinearMap.range Y.mulVecLin)+Module.finrank ℂ (LinearMap.range Z.mulVecLin)=
          Module.finrank ℂ (LinearMap.range X.mulVecLin) := by
  classical
  have dGram : CrossGram (fun a b => D a b) (fun a b => Dp a b) := by
    intro a b v w
    change ⟪(Dp a v:E'),(Dp b w:E')⟫_ℂ=⟪(D b v:E),(D a w:E)⟫_ℂ
    rw [(hOld a v).2,(hOld b w).2,(hOld b v).1,(hOld a w).1,g]
  have freep' := literal_three_by_n_product_free_primed_range D Dp dGram hA fullD₁ fullD₂ e f spanD spanDp M hM hRank free
  have hMp : partialFirst M=actualGramMatrix (fun p : Fin 3×Fin (Module.finrank ℂ Q) => Dp (e p.1) (f p.2)) := by
    rw [hM]
    ext i j
    exact (dGram (e i.1) (e j.1) (f i.2) (f j.2)).symm
  have freep : ∀ a : Fin 3→ℂ,∀ b : Fin (Module.finrank ℂ Q)→ℂ,
    (fun p : Fin 3×Fin (Module.finrank ℂ Q) => a p.1*b p.2)≠0 →
    (fun p : Fin 3×Fin (Module.finrank ℂ Q) => a p.1*b p.2)∉LinearMap.range
      (actualGramMatrix (fun p : Fin 3×Fin (Module.finrank ℂ Q) => Dp (e p.1) (f p.2))).mulVecLin := by
    simpa only [hMp] using freep'
  obtain ⟨H,hH⟩ := Submodule.exists_isCompl O
  let kH := Module.finBasis ℂ H
  have hc (i : Fin (Module.finrank ℂ H)) := literal_three_by_n_product_free_ambient_one_sided_rigidity C Cp g
    O Q S Sp D Dp hOld hA fullD₁ fullD₂ e f spanD spanDp M hM hRank free (kH i)
  obtain ⟨T,hT,hC⟩ := basis_common_corrections_assemble_both_projected_gram_blocks O H hH kH Q S Sp C Cp hc
  have hMatC : actualGramMatrix (fun p : Fin 3×Fin (Module.finrank ℂ Q) => C (e p.1) (f p.2))=M := by
    rw [hM]
    apply Matrix.ext
    intro i j
    change ⟪C (e i.1) (f i.2),C (e j.1) (f j.2)⟫_ℂ=⟪(D (e i.1) (f i.2):E),(D (e j.1) (f j.2):E)⟫_ℂ
    rw [(hOld _ _).1,(hOld _ _).1]
  have hMatCp : actualGramMatrix (fun p : Fin 3×Fin (Module.finrank ℂ Q) => Cp (e p.1) (f p.2))=
      actualGramMatrix (fun p : Fin 3×Fin (Module.finrank ℂ Q) => Dp (e p.1) (f p.2)) := by
    apply Matrix.ext
    intro i j
    change ⟪Cp (e i.1) (f i.2),Cp (e j.1) (f j.2)⟫_ℂ=⟪(Dp (e i.1) (f i.2):E'),(Dp (e j.1) (f j.2):E')⟫_ℂ
    rw [(hOld _ _).2,(hOld _ _).2]
  have hfree := fun a b (H : (fun p : Fin 3×Fin (Module.finrank ℂ Q) => a p.1*b p.2)≠0) =>
    hMatC.symm ▸ free a b H
  have hfreep := fun a b (H : (fun p : Fin 3×Fin (Module.finrank ℂ Q) => a p.1*b p.2)≠0) =>
    hMatCp.symm ▸ freep a b H
  have rigid (h : T) (q' : Q) :
      (Submodule.span ℂ (Set.range (fun p : Fin 3×Fin (Module.finrank ℂ Q) =>
        C (e p.1) (f p.2)))).orthogonalProjectionFn (C h q')=0 ∧
      (Submodule.span ℂ (Set.range (fun p : Fin 3×Fin (Module.finrank ℂ Q) =>
        Cp (e p.1) (f p.2)))).orthogonalProjectionFn (Cp h q')=0 := by
    have hh := hC h q'
    rw [←hS,←hSp]
    exact ⟨congrArg Subtype.val hh.1,congrArg Subtype.val hh.2⟩
  obtain ⟨proj,hsum,hY,hYp,hZ,hZp⟩ :=
    product_free_old_core_with_pure_and_null_columns_retained_ppt_split C (fun a => Cp a) g O T hT
      Q q hq ν e f p c split null l hl v vp pure purep hfree hfreep a b rigid
  let P := O.subtype.comp (O.linearProjOfIsCompl T hT)
  let Bq := Q.subtype.comp q
  have Yproj (a' : A) (b' : B) :
      S.orthogonalProjectionFn (C a' b')=C (P a') (Bq b') := by
    rw [hS]
    exact (proj a' b').1
  have rr := projected_gram_split_actual_rank (fun p : I₀×J₀ => C (a p.1) (b p.2)) fullGram S
  let F := fun p : I₀×J₀ => C (a p.1) (b p.2)
  let Yp := actualGramMatrix (fun p => S.orthogonalProjectionFn (F p))
  let Zp := actualGramMatrix (fun p => F p-S.orthogonalProjectionFn (F p))
  change Module.finrank ℂ (LinearMap.range Yp.mulVecLin)=Module.finrank ℂ S ∧
      Module.finrank ℂ (LinearMap.range Yp.mulVecLin)+Module.finrank ℂ (LinearMap.range Zp.mulVecLin)=
        Module.finrank ℂ (LinearMap.range (actualGramMatrix F).mulVecLin) at rr
  have fEq : (fun p : I₀×J₀ => S.orthogonalProjectionFn (F p)) =
      (fun p : I₀×J₀ => C (P (a p.1)) (Bq (b p.2))) := funext fun p => Yproj _ _
  have yEq : Yp = actualGramMatrix (fun p : I₀×J₀ => C (P (a p.1)) (Bq (b p.2))) :=
    congrArg actualGramMatrix fEq
  have zEq : Zp = actualGramMatrix (fun p : I₀×J₀ => F p-C (P (a p.1)) (Bq (b p.2))) := by
    change actualGramMatrix (fun p => F p-(fun p => S.orthogonalProjectionFn (F p)) p)=_
    rw [fEq]
  have xEq : actualGramMatrix F=X := hX.symm
  rw [yEq,zEq,xEq] at rr
  have dimS : Module.finrank ℂ S=Module.finrank ℂ Q+1 := by
    rw [←hMatC,matrix_gram_range_finrank_eq_column_span,←hS] at hRank
    exact hRank
  refine ⟨T,hT,hsum.trans hX.symm,hY,hYp,hZ,hZp,rr.1.trans dimS,rr.2⟩
#print axioms literal_surplus_one_three_row_core_with_null_pure_ppt_peel
end PPTRank
