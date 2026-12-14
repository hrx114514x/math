import Suite.RankV10ActualSharedAxisHyperplane
import Suite.RankV10ActualCommutingOldNormalsOriginalGram
namespace PPTRank
open scoped InnerProductSpace
set_option maxHeartbeats 2400000
/-- An actual nonorthogonal Gram neighbor whose cross rank is ≤1 has
one literal unit direction spanning its projected range. -/
theorem actual_cross_rank_one_nonorthogonal_range_has_unit_axis
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (L K : Submodule ℂ E)
    (rank : Module.finrank ℂ (LinearMap.range (K.orthogonalProjection.toLinearMap.comp L.subtype))≤1)
    (h : ∃ x∈L, ∃ y∈K, ⟪x,y⟫_ℂ≠0) :
    ∃ a : E, a∈K ∧ ⟪a,a⟫_ℂ=1 ∧
      projectedGramSubspace K L=Submodule.span ℂ ({a}:Set E) ∧
      ∃ x∈L, K.orthogonalProjection x≠0 := by
  obtain ⟨x,hx,y,hy,hxy⟩ := h
  let u : E := K.orthogonalProjection x
  have hU : K.orthogonalProjection x≠0 := by
    intro H
    exact hxy ((Submodule.mem_orthogonal' _ _).mp (Submodule.orthogonalProjection_eq_zero_iff.mp H) y hy)
  have hu : u≠0 := fun H => hU (Subtype.ext H)
  let a := ((‖u‖:ℝ):ℂ)⁻¹ • u
  have hNorm : ‖a‖=1 := by
    change ‖((‖u‖:ℝ):ℂ)⁻¹ • u‖=1
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg u),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  have hunit : ⟪a,a⟫_ℂ=1 := by rw [inner_self_eq_norm_sq_to_K,hNorm]; norm_num
  have ha : a≠0 := fun H => hu ((smul_eq_zero.mp H).resolve_left
    (inv_ne_zero (by exact_mod_cast (norm_ne_zero_iff.mpr hu))))
  have hSpan : Submodule.span ℂ {a} ≤ projectedGramSubspace K L :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr
      ((projectedGramSubspace K L).smul_mem _ ⟨x,hx,rfl⟩)
  have hRank : Module.finrank ℂ (projectedGramSubspace K L)≤1 := by
    rw [actual_projected_gram_subspace_finrank_eq_range]
    exact rank
  have hEq : Submodule.span ℂ {a}=projectedGramSubspace K L :=
    Submodule.eq_of_le_of_finrank_eq hSpan
      (le_antisymm (Submodule.finrank_mono hSpan) ((finrank_span_singleton (K:=ℂ) ha).symm ▸ hRank))
  exact ⟨a,K.smul_mem _ (K.orthogonalProjection x).2,hunit,hEq.symm,x,hx,hU⟩
#print axioms actual_cross_rank_one_nonorthogonal_range_has_unit_axis

theorem projective_span_exchange_of_independent_old_directions
    {A : Type*} [AddCommGroup A] [Module ℂ A] (x y d : A)
    (ind : LinearIndependent ℂ (![x,y] : Fin 2 → A))
    (hy : y∈Submodule.span ℂ ({x,d}:Set A)) :
    d∈Submodule.span ℂ ({x,y}:Set A) := by
  obtain ⟨s,t,H⟩ := Submodule.mem_span_pair.mp hy
  have ht : t≠0 := fun Ht => by
    have E : s • x=y := by simpa [Ht] using H
    have Z := (LinearIndependent.pair_iff.mp ind) s (-1)
      (by rw [neg_smul,one_smul,E,add_neg_cancel])
    exact neg_ne_zero.mpr one_ne_zero Z.2
  let S := Submodule.span ℂ ({x,y}:Set A)
  have hZ : t • d=y-s • x := by rw [←H,add_sub_cancel_left]
  have htd : t • d∈S := by
    rw [hZ]
    exact S.sub_mem (Submodule.subset_span (by simp)) (S.smul_mem _ (Submodule.subset_span (by simp)))
  exact (Submodule.smul_mem_iff _ ht).mp htd
#print axioms projective_span_exchange_of_independent_old_directions
end PPTRank
