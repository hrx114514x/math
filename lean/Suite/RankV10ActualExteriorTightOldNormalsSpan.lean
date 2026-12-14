import Suite.RankV10GramExteriorTightOperator
namespace PPTRank
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 2500000
/-- The actual old normal spaces cover the complete old output,
by the tight exterior partial trace itself. -/
theorem actual_exterior_tight_old_normals_span_output
    {E I : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (L : I → Submodule ℂ E)
    (hCross : ∀ i j, i≠j → Module.finrank ℂ
      (LinearMap.range ((L j).orthogonalProjection.toLinearMap.comp (L i).subtype))≤1)
    (hCount : (∑ i, (Module.finrank ℂ (L i)).choose 2)=(Module.finrank ℂ E).choose 2)
    (hDim : 1<Module.finrank ℂ E) : (⨆ i,L i)=⊤ := by
  classical
  let Z : Submodule ℂ E := ⨆ i,L i
  apply top_unique
  intro v _
  let P (i : I) : E →ₗ[ℂ] E := (L i).subtype.comp (L i).orthogonalProjection.toLinearMap
  have H := congrArg (fun W : E →ₗ[ℂ] E => W v) (gram_subspace_exterior_tight_operator_identity L hCross hCount)
  change ((∑ i, ((Module.finrank ℂ (L i):ℂ)-1) • P i) v) =
    (((Module.finrank ℂ E:ℂ)-1):ℂ) • v at H
  have hZ : (((Module.finrank ℂ E:ℂ)-1):ℂ) • v∈Z := by
    rw [←H,LinearMap.sum_apply]
    apply Z.sum_mem
    intro i _
    rw [LinearMap.smul_apply]
    exact Z.smul_mem _ ((le_iSup L i) ((L i).orthogonalProjection v).2)
  exact (Submodule.smul_mem_iff _ (sub_ne_zero.mpr (by exact_mod_cast ne_of_gt hDim))).mp hZ
#print axioms actual_exterior_tight_old_normals_span_output
end PPTRank

