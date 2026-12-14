import Suite.RankV10LiteralEdgeBoundBase
namespace PPTRank
open scoped InnerProductSpace Matrix BigOperators
set_option maxHeartbeats 2600000
set_option maxRecDepth 1024

theorem actual_orthonormal_group_embedding_matches_inner_coordinates
    {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (f : ι→E) (hf : Orthonormal ℂ f) :
    ∃ J : EuclideanSpace ℂ ι→ₗᵢ[ℂ] E,
      ∀ (v : EuclideanSpace ℂ ι) (x : E) (y : EuclideanSpace ℂ ι),
        (∀ i,⟪f i,x⟫_ℂ=y i)→⟪J v,x⟫_ℂ=⟪v,y⟫_ℂ := by
  classical
  let t : Finset ι := Finset.univ
  let S := Submodule.span ℂ (t.image f : Set E)
  let e : ι ≃ {i // i∈t} :=
    ⟨fun i=>⟨i,Finset.mem_univ i⟩,Subtype.val,fun _=>rfl,fun _=>rfl⟩
  let b : OrthonormalBasis ι ℂ S := (OrthonormalBasis.span hf t).reindex e.symm
  have hb (i : ι) : (b i:E)=f i := by
    change (((OrthonormalBasis.span hf t).reindex e.symm) i:E)=f i
    rw [OrthonormalBasis.reindex_apply,Equiv.symm_symm,OrthonormalBasis.span_apply]
    rfl
  let J : EuclideanSpace ℂ ι→ₗᵢ[ℂ] E := S.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  refine ⟨J,?_⟩
  intro v x y hy
  let z := S.orthogonalProjection x
  have H : b.repr z=y := by
    funext i
    rw [b.repr_apply_apply]
    change ⟪b i,S.orthogonalProjection x⟫_ℂ=y i
    rw [S.inner_orthogonalProjection_eq_of_mem_left,hb,hy]
  calc
    ⟪J v,x⟫_ℂ = ⟪b.repr.symm v,z⟫_ℂ := by
      change _ = ⟪b.repr.symm v,S.orthogonalProjection x⟫_ℂ
      rw [S.inner_orthogonalProjection_eq_of_mem_left]
      rfl
    _ = _ := by
      rw [← b.repr.inner_map_map,b.repr.apply_symm_apply,H]

theorem actual_old_orthonormal_matrix_group_is_nonnormal_somewhere
    {A B E E' n : Type}
    [Fintype n] [Nonempty n] [DecidableEq n]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→ₗ[ℂ] E')
    (g : CrossGram (fun a b=> C a b) (fun a b=>Cp a b))
    (noRows : NoMatchedProductRow (fun a b=>C a b) (fun a b=>Cp a b))
    (v : n→E) (vp : n→E') (hv : Orthonormal ℂ v) (hvp : Orthonormal ℂ vp)
    (P : B→ₗ[ℂ] EuclideanSpace ℂ n) (hP : Function.Surjective P)
    (M : A→ₗ[ℂ] Matrix n n ℂ) (u₀ : A) (hu₀ : M u₀=1)
    (row : ∀ a b j,⟪v j,C a b⟫_ℂ=(Matrix.toEuclideanLin (M a) (P b)) j)
    (rowp : ∀ a b j,⟪vp j,Cp a b⟫_ℂ=(Matrix.toEuclideanLin (M a)ᴴ (P b)) j) :
    ∃ a,(M a)ᴴ*M a≠M a*(M a)ᴴ := by
  obtain ⟨J,hJ⟩ := actual_orthonormal_group_embedding_matches_inner_coordinates v hv
  obtain ⟨Jp,hJp⟩ := actual_orthonormal_group_embedding_matches_inner_coordinates vp hvp
  exact row_exclusion_normalized_external_matrix_has_nonnormal_direction
    C Cp g noRows J Jp P hP M u₀ hu₀
    (fun a b w=>hJ w _ _ (row a b)) (fun a b w=>hJp w _ _ (rowp a b))

#print axioms actual_orthonormal_group_embedding_matches_inner_coordinates
#print axioms actual_old_orthonormal_matrix_group_is_nonnormal_somewhere
end PPTRank
