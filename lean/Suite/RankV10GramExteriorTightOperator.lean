import Suite.RankV10GramExteriorTightIdentity

namespace PPTRank
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 2500000

private theorem orthogonal_projection_coordinate_entry
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (L : Submodule ℂ E) (i k : Fin (Module.finrank ℂ E)) :
    (stdOrthonormalBasis ℂ E).repr ((L.orthogonalProjection (stdOrthonormalBasis ℂ E k) : L):E) i =
      ∑ a : Fin (Module.finrank ℂ L),
        (stdOrthonormalBasis ℂ E).repr ((stdOrthonormalBasis ℂ L a : L):E) i *
          star ((stdOrthonormalBasis ℂ E).repr ((stdOrthonormalBasis ℂ L a : L):E) k) := by
  let f := stdOrthonormalBasis ℂ E
  let b := stdOrthonormalBasis ℂ L
  let P : E →ₗ[ℂ] ℂ := (PiLp.projₗ 2 (fun _ : Fin (Module.finrank ℂ E) => ℂ) i).comp f.repr.toLinearEquiv.toLinearMap
  have H := congrArg (fun y : L => P y) (b.orthogonalProjection_eq_sum (f k))
  change P ((L.orthogonalProjection (f k):L):E) = P ((∑ a, inner (𝕜:=ℂ) (b a:E) (f k) • b a : L):E) at H
  change P ((L.orthogonalProjection (f k) : L):E) = _
  rw [H]
  simp only [Submodule.coe_sum,Submodule.coe_smul,map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a _
  change inner (𝕜:=ℂ) (b a:E) (f k) * ((stdOrthonormalBasis ℂ E).repr (b a:E) i) =
    ((stdOrthonormalBasis ℂ E).repr (b a:E) i) * star (f.repr (b a:E) k)
  rw [f.repr_apply_apply (b a:E) k]
  have hh : star (inner (𝕜:=ℂ) (f k) (b a:E)) = inner (𝕜:=ℂ) (b a:E) (f k) := inner_conj_symm _ _
  rw [hh,mul_comm]

/-- Actual operator identity `∑ (dim L_i−1) P_i = (dim E−1) I` for a
saturated exterior-square Gram partition. -/
theorem gram_subspace_exterior_tight_operator_identity
    {E J : Type*} [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (L : J → Submodule ℂ E)
    (hCross : ∀ i j, i ≠ j →
      Module.finrank ℂ (LinearMap.range ((L j).orthogonalProjection.toLinearMap.comp (L i).subtype)) ≤ 1)
    (hCount : (∑ i, (Module.finrank ℂ (L i)).choose 2) = (Module.finrank ℂ E).choose 2) :
    (∑ j, ((Module.finrank ℂ (L j):ℂ)-1) •
      ((L j).subtype.comp (L j).orthogonalProjection.toLinearMap)) =
      ((Module.finrank ℂ E:ℂ)-1) • (LinearMap.id : E →ₗ[ℂ] E) := by
  classical
  let f := stdOrthonormalBasis ℂ E
  apply f.toBasis.ext
  intro k
  apply f.repr.injective
  ext i
  have hEntry := gram_subspace_exterior_tight_coordinate_identity L hCross hCount i k
  let P : E →ₗ[ℂ] ℂ := (PiLp.projₗ 2 (fun _ : Fin (Module.finrank ℂ E) => ℂ) i).comp f.repr.toLinearEquiv.toLinearMap
  change P ((∑ j, ((Module.finrank ℂ (L j):ℂ)-1) •
    ((L j).subtype.comp (L j).orthogonalProjection.toLinearMap)) (f k)) =
      P ((((Module.finrank ℂ E:ℂ)-1) • (LinearMap.id : E →ₗ[ℂ] E)) (f k))
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,Submodule.subtype_apply,
    ContinuousLinearMap.coe_coe,map_sum,map_smul,smul_eq_mul,LinearMap.id_apply]
  have hδ : P (f k) = if i=k then 1 else 0 := by
    change f.repr (f k) i = _
    rw [f.repr_self]
    by_cases h : i=k
    · subst k
      simp
    · simp [EuclideanSpace.single_apply,h,Ne.symm h]
  rw [hδ,← hEntry]
  apply Finset.sum_congr rfl
  intro j _
  rw [show P ((L j).orthogonalProjection (f k):E) = _ from orthogonal_projection_coordinate_entry (L j) i k]

#print axioms gram_subspace_exterior_tight_operator_identity
end PPTRank
