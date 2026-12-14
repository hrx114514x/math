import Suite.RankV10ThreeByNZeroComponentDimension

open scoped InnerProductSpace
namespace PPTRank
set_option maxHeartbeats 2100000

/-- Source exterior partition input: between two distinct actual first
zero fibers, the orthogonal projection from the first Gram image to the
second has rank at most one. This establishes the linear statement
before passing to exterior squares and the separate global equality. -/
theorem three_by_n_distinct_component_projection_rank_le_one
    {A B E E' : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp)
    (e : Basis (Fin 3) ℂ A) (xj : A) (hxj : xj ≠ 0)
    (hdist : Submodule.span ℂ {e 0} ≠ Submodule.span ℂ {xj})
    (hE : Module.finrank ℂ E = Module.finrank ℂ B + 1)
    (htwo : ∀ b : B, b ≠ 0 → 2 ≤ Module.finrank ℂ (LinearMap.range (C.flip b)))
    (hBi : LinearMap.ker (C (e 0)) ≠ ⊥) :
    let Li := gramSpan C ⊤ (LinearMap.ker (C (e 0)))
    let Lj := gramSpan C ⊤ (LinearMap.ker (C xj))
    Module.finrank ℂ (LinearMap.range
      (Lj.orthogonalProjection.toLinearMap.comp Li.subtype)) ≤ 1 := by
  classical
  dsimp only
  let Bi := LinearMap.ker (C (e 0))
  let Bj := LinearMap.ker (C xj)
  let Li := gramSpan C ⊤ Bi
  let Lj := gramSpan C ⊤ Bj
  let P : Li →ₗ[ℂ] Lj := Lj.orthogonalProjection.toLinearMap.comp Li.subtype
  change Module.finrank ℂ (LinearMap.range P) ≤ 1
  have hA : Module.finrank ℂ A = 3 := by simpa using Module.finrank_eq_card_basis e
  have hdz : Disjoint Bi Bj :=
    distinct_first_lines_have_disjoint_second_fibers C hA htwo (e 0) xj (e.ne_zero 0) hxj hdist
  let Q : Bi →ₗ[ℂ] Li := ((C xj).comp Bi.subtype).codRestrict Li
    (fun b => Submodule.subset_span ⟨xj,Submodule.mem_top,b,b.2,rfl⟩)
  have hQ : Function.Injective Q := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro b hb
    apply Subtype.ext
    have hc : C xj b = 0 := congrArg (fun z : Li => (z:E)) hb
    exact Submodule.disjoint_def.mp hdz b b.2 hc
  have hP : LinearMap.range Q ≤ LinearMap.ker P := by
    rintro _ ⟨b,rfl⟩
    apply LinearMap.mem_ker.mpr
    change Lj.orthogonalProjection (C xj b) = 0
    apply Submodule.orthogonalProjection_eq_zero_iff.mpr
    apply (Submodule.mem_orthogonal Lj _).mpr
    intro z hz
    change z ∈ gramSpan C ⊤ Bj at hz
    unfold gramSpan at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a,_,y,hy,rfl⟩ := hz
      rw [← inner_conj_symm]
      change starRingEnd ℂ ⟪C xj b,C a y⟫_ℂ = 0
      rw [(orthog_of_product_zero g (show C xj y = 0 from hy) a b).1, map_zero]
    | zero => simp
    | add z w hz hw ihz ihw => simp [inner_add_left,ihz,ihw]
    | smul a z hz ih => simp [inner_smul_left,ih]
  have hDim := three_by_n_zero_component_image_dimension C Cp g e hE htwo hBi
  have hRank := P.finrank_range_add_finrank_ker
  have hm := Submodule.finrank_mono hP
  have hb := (LinearEquiv.ofInjective Q hQ).finrank_eq
  change Module.finrank ℂ Li = Module.finrank ℂ Bi + 1 at hDim
  omega

#print axioms three_by_n_distinct_component_projection_rank_le_one
end PPTRank
