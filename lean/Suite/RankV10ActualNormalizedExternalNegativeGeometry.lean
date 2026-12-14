import Suite.RankV10EveryGoodSliceResidualCancel
import Suite.RankV10GoodSlicePrescribedComplement

namespace PPTRank
open scoped Matrix InnerProductSpace ComplexOrder BigOperators
set_option maxHeartbeats 5200000

private theorem inner_old_axis_orthogonalProjectionFn_for_negative_geometry
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (S : Submodule ℂ E) (x y : E) (hx : x ∈ S) :
    ⟪x,S.orthogonalProjectionFn y⟫_ℂ=⟪x,y⟫_ℂ := by
  have H := (Submodule.mem_orthogonal S _).mp (Submodule.sub_orthogonalProjection_mem_orthogonal y) x hx
  change ⟪x,y-S.orthogonalProjectionFn y⟫_ℂ=0 at H
  rw [inner_sub_right] at H
  exact (sub_eq_zero.mp H).symm

theorem actual_normalized_external_groups_have_negative_witness_geometry
    {A B E E' ι : Type} [Fintype ι]
    [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B →ₗ[ℂ] E')
    (g : CrossGram (fun a b => C a b) (fun a b => Cp a b))
    (noRows : NoMatchedProductRow (fun a b => C a b) (fun a b => Cp a b))
    (U : Submodule ℂ A) (l : ι → U →ₗ[ℂ] ℂ)
    (n K : ι → Type) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, Nonempty (n i)]
    (emb : ∀ i, EuclideanSpace ℂ (n i) →ₗ[ℂ] B)
    (P : ∀ i, B →ₗ[ℂ] EuclideanSpace ℂ (n i))
    (hP : ∀ i x, P i (emb i x)=x)
    (crossP : ∀ i j, i≠j → ∀ x, P i (emb j x)=0)
    (J : ∀ i, EuclideanSpace ℂ (n i) →ₗᵢ[ℂ] E)
    (Jp : ∀ i, EuclideanSpace ℂ (n i) →ₗᵢ[ℂ] E')
    (old : ∀ (u : U) i x, C u (emb i x)=l i u • J i x)
    (oldp : ∀ (u : U) i x, Cp u (emb i x)=star (l i u) • Jp i x)
    (u₀ : ι → U) (hu₀ : ∀ i, l i (u₀ i)=1)
    (gen : ∀ i, K i → B)
    (cover : ∀ i b, b-emb i (P i b) ∈ Submodule.span ℂ (Set.range (gen i)))
    (sep : ∀ i k, ∃ u : U, l i u=1 ∧ C u (gen i k)=0)
    :
    let S := gramSpan C U ⊤
    let Sp := primedOldSpan (fun a b=>Cp a b) U
    ∃ M : ∀ i,A→ₗ[ℂ] Matrix (n i) (n i) ℂ,
      (∀ i,∃ h : A,(M i h)ᴴ*M i h≠M i h*(M i h)ᴴ) ∧
      (∀ i (u : U),M i u=l i u • (1:Matrix (n i) (n i) ℂ)) ∧
      ∀ h : A,(∀ i,(M i h)ᴴ*M i h≠M i h*(M i h)ᴴ) →
      let D := S.orthogonalProjection.toLinearMap.comp (C h)
      let Dp := Sp.orthogonalProjection.toLinearMap.comp (Cp h)
      ∃ v : ι→B,
        (∀ i,‖D (v i)‖^2-‖Dp (v i)‖^2<0) ∧
        (∀ i j,i≠j→⟪D (v i),D (v j)⟫_ℂ=0 ∧ ⟪Dp (v i),Dp (v j)⟫_ℂ=0) ∧
        (∀ z : B,(∀ i,P i z=0)→∀ i,⟪D (v i),D z⟫_ℂ=0 ∧ ⟪Dp (v i),Dp z⟫_ℂ=0) := by
  classical
  let S := gramSpan C U ⊤
  let Sp := primedOldSpan (fun a b => Cp a b) U
  choose M hn row rowp proj projp using
    (fun i => normalized_group_whole_old_projections C Cp g U (l i) (emb i) (P i) (hP i)
      (J i) (Jp i) (fun u => old u i) (fun u => oldp u i) (u₀ i) (hu₀ i)
      (gen i) (cover i) (sep i))
  have hit (i : ι) : ∃ h : A, (M i h)ᴴ*M i h ≠ M i h*(M i h)ᴴ :=
    row_exclusion_normalized_external_matrix_has_nonnormal_direction (E:=E) (E':=E') (n:=n i)
      C Cp g noRows (J i) (Jp i) (P i) (fun x => ⟨emb i x,hP i x⟩)
      (M i) (u₀ i) (hn i) (row i) (rowp i)
  have hScalar (i : ι) (u : U) : M i u=l i u • (1:Matrix (n i) (n i) ℂ) :=
    normalized_pure_block_matrix_old_value_is_scalar C U (l i) (emb i) (P i) (hP i) (J i)
      (fun u=>old u i) (M i) (row i) u
  refine ⟨M,hit,hScalar,?_⟩
  intro h hn
  choose x hx using (fun i => nonnormal_negative_matrix_test (M i h) (hn i))
  let L (i : ι) := (WithLp.equiv 2 (n i → ℂ)).symm
  let v (i : ι) := emb i (L i (x i))
  let D := S.orthogonalProjection.toLinearMap.comp (C h)
  let Dp := Sp.orthogonalProjection.toLinearMap.comp (Cp h)
  have hp (i : ι) (y : EuclideanSpace ℂ (n i)) : C (u₀ i) (emb i y)=J i y := by
    rw [old,hu₀,one_smul]
  have hpp (i : ι) (y : EuclideanSpace ℂ (n i)) : Cp (u₀ i) (emb i y)=Jp i y := by
    rw [oldp,hu₀,star_one,one_smul]
  have neg (i : ι) : ‖D (v i)‖^2 - ‖Dp (v i)‖^2<0 := by
    change ‖S.orthogonalProjectionFn (C h (emb i (L i (x i))))‖^2 -
      ‖Sp.orthogonalProjectionFn (Cp h (emb i (L i (x i))))‖^2<0
    rw [proj,projp,LinearIsometry.norm_map,LinearIsometry.norm_map,
      projected_adjoint_norm_diff_eq_commutator]
    exact hx i
  have orth (i j : ι) (hij : i≠j) : ⟪D (v i),D (v j)⟫_ℂ=0 ∧ ⟪Dp (v i),Dp (v j)⟫_ℂ=0 := by
    change ⟪S.orthogonalProjectionFn (C h (v i)),S.orthogonalProjectionFn (C h (v j))⟫_ℂ=0 ∧
      ⟪Sp.orthogonalProjectionFn (Cp h (v i)),Sp.orthogonalProjectionFn (Cp h (v j))⟫_ℂ=0
    dsimp only [v]
    rw [proj,proj,projp,projp]
    constructor
    · rw [←hp j,row,crossP i j hij,map_zero,inner_zero_right]
    · rw [←hpp j,rowp,crossP i j hij,map_zero,inner_zero_right]
  refine ⟨v,neg,orth,?_⟩
  intro z hz
  have innerOrth (i : ι) : ⟪D (v i),D z⟫_ℂ=0 ∧ ⟪Dp (v i),Dp z⟫_ℂ=0 := by
    have hS (y : EuclideanSpace ℂ (n i)) : J i y ∈ S := by
      rw [←hp]
      exact Submodule.subset_span ⟨u₀ i,(u₀ i).2,emb i y,Submodule.mem_top,rfl⟩
    have hSp (y : EuclideanSpace ℂ (n i)) : Jp i y ∈ Sp := by
      rw [←hpp]
      exact Submodule.subset_span ⟨u₀ i,(u₀ i).2,emb i y,rfl⟩
    change ⟪S.orthogonalProjectionFn (C h (v i)),S.orthogonalProjectionFn (C h z)⟫_ℂ=0 ∧
      ⟪Sp.orthogonalProjectionFn (Cp h (v i)),Sp.orthogonalProjectionFn (Cp h z)⟫_ℂ=0
    dsimp only [v]
    rw [proj,projp]
    constructor
    · rw [inner_old_axis_orthogonalProjectionFn_for_negative_geometry _ _ _ (hS _),row,hz,map_zero,inner_zero_right]
    · rw [inner_old_axis_orthogonalProjectionFn_for_negative_geometry _ _ _ (hSp _),rowp,hz,map_zero,inner_zero_right]
  exact innerOrth

end PPTRank

#print axioms PPTRank.actual_normalized_external_groups_have_negative_witness_geometry
