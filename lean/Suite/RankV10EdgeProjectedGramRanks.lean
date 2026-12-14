import Suite.RankV10InnerGramIncrement
import Suite.RankV10RetainedOldCoreProjection
open scoped Matrix InnerProductSpace ComplexOrder
namespace PPTRank
set_option maxHeartbeats 1200000

private theorem span_image_explicit {E F I : Type*}
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (P : E →ₗ[ℂ] F) (v : I → E) (vtop : Submodule.span ℂ (Set.range v) = ⊤) :
    Submodule.span ℂ (Set.range (fun i => P (v i))) = LinearMap.range P := by
  have H : P '' Set.range v = Set.range (fun i => P (v i)) := by
    ext x
    constructor
    · rintro ⟨y,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨v i,⟨i,rfl⟩,rfl⟩
  rw [←H,←Submodule.map_span,vtop,Submodule.map_top]

/-- The actual rank additivity of the retained and residual Gram pieces,
constructed by true orthogonal projection in the exact original Gram space. -/
theorem projected_gram_split_actual_rank
    {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E]
    (F : I → E) (full : Submodule.span ℂ (Set.range F) = ⊤)
    (S : Submodule ℂ E) :
    let X := actualGramMatrix F
    let Y := actualGramMatrix (fun i => S.orthogonalProjectionFn (F i))
    let Z := actualGramMatrix (fun i => F i - S.orthogonalProjectionFn (F i))
    Module.finrank ℂ (LinearMap.range Y.mulVecLin) = Module.finrank ℂ S ∧
    Module.finrank ℂ (LinearMap.range Y.mulVecLin) +
      Module.finrank ℂ (LinearMap.range Z.mulVecLin) =
      Module.finrank ℂ (LinearMap.range X.mulVecLin) := by
  classical
  let P : E →ₗ[ℂ] E := S.subtype.comp S.orthogonalProjection.toLinearMap
  have pRange : LinearMap.range P = S := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact S.orthogonalProjectionFn_mem y
    · intro h
      exact ⟨x,Submodule.orthogonalProjection_eq_self_iff.mpr h⟩
  have rRange : LinearMap.range (LinearMap.id-P) = Sᗮ := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact Submodule.sub_orthogonalProjection_mem_orthogonal y
    · intro h
      refine ⟨x,?_⟩
      have z : P x=0 :=
        congrArg Subtype.val (Submodule.orthogonalProjection_eq_zero_iff.mpr h)
      change x-P x=x
      rw [z,sub_zero]
  have hY := span_image_explicit P F full
  have hZ := span_image_explicit (LinearMap.id-P) F full
  rw [pRange] at hY
  rw [rRange] at hZ
  change Submodule.span ℂ (Set.range (fun i => S.orthogonalProjectionFn (F i)))=S at hY
  change Submodule.span ℂ (Set.range (fun i => F i-S.orthogonalProjectionFn (F i)))=Sᗮ at hZ
  dsimp only
  simp only [matrix_gram_range_finrank_eq_column_span]
  rw [hY,hZ,full,finrank_top]
  exact ⟨rfl,S.finrank_add_finrank_orthogonal⟩
#print axioms projected_gram_split_actual_rank
end PPTRank
