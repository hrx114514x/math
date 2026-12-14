import Suite.RankV10CodimOneNormalProductExpansion
import Suite.RankV10OneResidualDiagonalFromCrossGram
import Suite.RankV10ArbitraryGroupedExternalCount

namespace PPTRank
open scoped Matrix InnerProductSpace BigOperators
set_option maxHeartbeats 4200000

/-- Given an actual full second pure grouping on a first hyperplane,
the original crossed Gram maps themselves force a literal rank-sized
pure expansion of a one-row enlargement with no rank-one slices. -/
theorem actual_codim_one_pure_groups_have_orthonormal_product_rows
    {I A B E E' : Type*} [Fintype I]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (n K : I→Type*) [∀ i,Fintype (n i)] [∀ i,DecidableEq (n i)] [∀ i,Nonempty (n i)]
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (U : Submodule ℂ A) (h : A) (α : A→ₗ[ℂ] U) (β : A→ₗ[ℂ] ℂ)
    (splitA : ∀ a,(α a:A)+β a•h=a)
    (emb : ∀ i,EuclideanSpace ℂ (n i) →ₗ[ℂ] B)
    (P : ∀ i,B→ₗ[ℂ] EuclideanSpace ℂ (n i))
    (proj : ∀ i y,P i (emb i y)=y) (crossP : ∀ i j,i≠j→∀ y,P i (emb j y)=0)
    (splitB : ∀ b,∑ i,emb i (P i b)=b)
    (J : ∀ i,EuclideanSpace ℂ (n i) →ₗᵢ[ℂ] E) (l : I→U→ₗ[ℂ] ℂ)
    (u₀ : I→U) (units : ∀ i,l i (u₀ i)=1)
    (old : ∀ i (u : U) y,C u (emb i y)=l i u•J i y)
    (gen : ∀ i,K i→B)
    (cover : ∀ i b,b-emb i (P i b)∈Submodule.span ℂ (Set.range (gen i)))
    (sep : ∀ i k,∃ u : U,l i u=1∧C u (gen i k)=0)
    (dS : Module.finrank ℂ (gramSpan C U ⊤)+1=Module.finrank ℂ E)
    (dE : Fintype.card (Option (Σ i,Fin (Fintype.card (n i))))=Module.finrank ℂ E)
    (spread : ∀ i : I,∃ j : I,i≠j)
    (noOne : ∀ b : B,b≠0→Module.finrank ℂ (LinearMap.range (C.flip b))≠1) :
    ∃ (w : OrthonormalBasis (Option (Σ i,Fin (Fintype.card (n i)))) ℂ E)
      (p : Option (Σ i,Fin (Fintype.card (n i))) → A→ₗ[ℂ]ℂ)
      (q : Option (Σ i,Fin (Fintype.card (n i))) → B→ₗ[ℂ]ℂ),
      ∀ k a b, ⟪w k,C a b⟫_ℂ=p k a*q k b := by
  classical
  let S := gramSpan C U ⊤
  let Sp := primedOldSpan (fun a b => Cp a b) U
  let D := S.orthogonalProjection.toLinearMap.comp (C h)
  let Dp := Sp.orthogonalProjection.toLinearMap.comp (Cp h)
  choose Jp oldp using fun i =>
    normalized_old_pure_group_has_primed_isometry C Cp g U (l i) (emb i) (J i)
      (fun u => old i u) (u₀ i) (units i)
  choose M hn hRow hRowp hProj hProjp using fun i =>
    normalized_group_whole_old_projections C Cp g U (l i) (emb i) (P i) (proj i) (J i) (Jp i)
      (fun u => old i u) (oldp i) (u₀ i) (units i) (gen i) (cover i) (sep i)
  obtain ⟨w,r,ws,wunit,dec,pos⟩ := true_one_residual_diagonal_from_crossgram C Cp g h S Sp dS
  have hJ (i : I) (y : EuclideanSpace ℂ (n i)) : C (u₀ i) (emb i y)=J i y := by
    rw [old,units,one_smul]
  have hJp (i : I) (y : EuclideanSpace ℂ (n i)) : Cp (u₀ i) (emb i y)=Jp i y := by
    rw [oldp,units,star_one,one_smul]
  have orth (i j : I) (hne : i≠j) (x : EuclideanSpace ℂ (n i)) (y : EuclideanSpace ℂ (n j)) :
      ⟪J i x,J j y⟫_ℂ=0 := by
    rw [←hJ j,hRow i,crossP i j hne,map_zero,inner_zero_right]
  have orthp (i j : I) (hne : i≠j) (x : EuclideanSpace ℂ (n i)) (y : EuclideanSpace ℂ (n j)) :
      ⟪Jp i x,Jp j y⟫_ℂ=0 := by
    rw [←hJp j,hRowp i,crossP i j hne,map_zero,inner_zero_right]
  have orthe (i j : I) (hne : i≠j) (x : EuclideanSpace ℂ (n i)) (y : EuclideanSpace ℂ (n j)) :
      ⟪D (emb j y),D (emb i x)⟫_ℂ=0∧⟪Dp (emb j y),Dp (emb i x)⟫_ℂ=0 := by
    change ⟪S.orthogonalProjectionFn (C h (emb j y)),S.orthogonalProjectionFn (C h (emb i x))⟫_ℂ=0 ∧
      ⟪Sp.orthogonalProjectionFn (Cp h (emb j y)),Sp.orthogonalProjectionFn (Cp h (emb i x))⟫_ℂ=0
    rw [hProj,hProj,hProjp,hProjp]
    exact ⟨orth j i hne.symm _ _, orthp j i hne.symm _ _⟩
  have hblock (i : I) (x : EuclideanSpace ℂ (n i)) :
      signedBlockNorm D Dp (emb i x)=
        ‖Matrix.toEuclideanLin (M i h) x‖^2-‖Matrix.toEuclideanLin (M i h)ᴴ x‖^2 := by
    change ‖S.orthogonalProjectionFn (C h (emb i x))‖^2-
      ‖Sp.orthogonalProjectionFn (Cp h (emb i x))‖^2=_
    rw [hProj,hProjp,LinearIsometry.norm_map,LinearIsometry.norm_map]
  have added (i : I) (x : EuclideanSpace ℂ (n i)) :
      C h (emb i x)=J i (Matrix.toEuclideanLin (M i h) x)+r (emb i x)•w := by
    have hh := dec (emb i x)
    change C h (emb i x)=S.orthogonalProjectionFn (C h (emb i x))+r (emb i x)•w at hh
    rwa [hProj] at hh
  have oW (i : I) (x : EuclideanSpace ℂ (n i)) : ⟪w,J i x⟫_ℂ=0 := by
    have jm : J i x∈S := by
      rw [←hJ]
      exact Submodule.subset_span ⟨u₀ i,(u₀ i).2,emb i x,Submodule.mem_top,rfl⟩
    have Z := (Submodule.mem_orthogonal S w).mp ws (J i x) jm
    rw [←inner_conj_symm,Z,map_zero]
  have embI (i : I) : Function.Injective (emb i) := Function.LeftInverse.injective (proj i)
  have splitA' (a : A) : ∃ u : U,∃ t : ℂ,a=(u:A)+t•h := ⟨α a,β a,(splitA a).symm⟩
  let De := S.subtype.comp D
  let Dpe := Sp.subtype.comp Dp
  have posE : ∀ b,0≤signedBlockNorm De Dpe b+‖r b‖^2 := pos
  have blockE (i : I) (x : EuclideanSpace ℂ (n i)) :
      signedBlockNorm De Dpe (emb i x)=
        ‖Matrix.toEuclideanLin (M i h) x‖^2-‖Matrix.toEuclideanLin (M i h)ᴴ x‖^2 := hblock i x
  have orthE (i j : I) (hne : i≠j) (x : EuclideanSpace ℂ (n i)) (y : EuclideanSpace ℂ (n j)) :
      ⟪De (emb j y),De (emb i x)⟫_ℂ=0∧⟪Dpe (emb j y),Dpe (emb i x)⟫_ℂ=0 := orthe i j hne x y
  have Mnormal := codim_one_no_rank_one_forces_all_normal C U h splitA' n emb embI J l u₀ units
    De Dpe r w (fun i=>M i h) posE blockE orthE old added spread noOne
  exact codim_one_normal_blocks_have_orthonormal_product_rows n C U h α β splitA emb P splitB
    J l (fun i=>M i h) Mnormal w r wunit oW orth old added dE

end PPTRank

#print axioms PPTRank.actual_codim_one_pure_groups_have_orthonormal_product_rows
