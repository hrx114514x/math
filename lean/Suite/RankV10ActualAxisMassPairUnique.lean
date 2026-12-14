import Suite.RankV10GramExteriorTightOperator
namespace PPTRank
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 2600000
theorem actual_coordinate_projection_axis_indicator
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype F] [DecidableEq F]
    (b : OrthonormalBasis F ℂ E) (L : Submodule ℂ E)
    (S : Set F) (hS : L=Submodule.span ℂ (b '' S)) (i : F)
    [Decidable (i∈S)] :
    (L.orthogonalProjection (b i):E) = if i∈S then b i else 0 := by
  classical
  by_cases hi : i∈S
  · rw [if_pos hi]
    exact Submodule.orthogonalProjection_eq_self_iff.mpr (hS ▸ Submodule.subset_span ⟨i,hi,rfl⟩)
  · rw [if_neg hi]
    have H : L ≤ (ℂ ∙ b i)ᗮ := by
      rw [hS]
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      have hne : i≠j := fun H => hi (H.symm ▸ hj)
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (b.orthonormal.2 hne)
    have hiz : b i∈Lᗮ := (Submodule.mem_orthogonal' _ _).mpr fun x hx =>
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (H hx)
    exact congrArg Subtype.val (Submodule.orthogonalProjection_eq_zero_iff.mpr hiz)

/-- The actual tight exterior operator makes every occupied coordinate
axis have total projective line weight exactly r-1. -/
theorem actual_commuting_axis_has_exact_total_weight
    {E F J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype F] [DecidableEq F] [Fintype J]
    (b : OrthonormalBasis F ℂ E) (L : J → Submodule ℂ E)
    (S : J → Set F) [∀ j i, Decidable (i∈S j)]
    (hS : ∀ j, L j=Submodule.span ℂ (b '' S j))
    (hCross : ∀ i j, i≠j → Module.finrank ℂ
      (LinearMap.range ((L j).orthogonalProjection.toLinearMap.comp (L i).subtype))≤1)
    (hCount : (∑ i, (Module.finrank ℂ (L i)).choose 2)=(Module.finrank ℂ E).choose 2)
    (hPos : ∀ j, 0<Module.finrank ℂ (L j)) (i : F) :
    (∑ j, if i∈S j then Module.finrank ℂ (L j)-1 else 0)=Module.finrank ℂ E-1 := by
  classical
  let T : E →ₗ[ℂ] ℂ := (innerSL ℂ (b i)).toLinearMap
  have hu : T (b i)=1 := by
    change ⟪b i,b i⟫_ℂ=1
    simpa using (orthonormal_iff_ite.mp b.orthonormal i i)
  let k (j : J) := Module.finrank ℂ (L j)
  let r := Module.finrank ℂ E
  have h := congrArg (fun M : E →ₗ[ℂ] E => T (M (b i)))
    (gram_subspace_exterior_tight_operator_identity L hCross hCount)
  change T ((∑ j, ((k j:ℂ)-1) •
    ((L j).subtype.comp (L j).orthogonalProjection.toLinearMap)) (b i)) =
    T (((r:ℂ)-1) • b i) at h
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,Submodule.subtype_apply,
    ContinuousLinearMap.coe_coe,map_sum,map_smul,smul_eq_mul,hu,mul_one,
    actual_coordinate_projection_axis_indicator b _ _ (hS _) i] at h
  have hh : (∑ j, (if i∈S j then ((k j:ℂ)-1) else 0))=(r:ℂ)-1 := by
    convert h using 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : i∈S j <;> simp [hj,hu]
  have hr : 1≤r := Module.finrank_pos_iff.mpr ⟨b i,0,b.orthonormal.ne_zero i⟩
  have ik (j : J) : 1≤k j := hPos j
  have hr' : ((r-1:ℕ):ℂ)=(r:ℂ)-1 := by rw [Nat.cast_sub hr,Nat.cast_one]
  rw [←hr'] at hh
  have he (j : J) : (if i∈S j then ((k j:ℂ)-1) else 0) =
      ((if i∈S j then k j-1 else 0 : ℕ):ℂ) := by
    by_cases hj : i∈S j <;> simp [hj,Nat.cast_sub (ik j)]
  simp only [he,←Nat.cast_sum] at hh
  exact Nat.cast_injective hh
#print axioms actual_coordinate_projection_axis_indicator
#print axioms actual_commuting_axis_has_exact_total_weight
theorem actual_cross_rank_one_enforces_axis_pair_uniqueness
    {E F J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype F]
    (b : OrthonormalBasis F ℂ E) (L : J → Submodule ℂ E)
    (hCross : ∀ i j, i≠j → Module.finrank ℂ
      (LinearMap.range ((L j).orthogonalProjection.toLinearMap.comp (L i).subtype))≤1)
    (e f : F) (hef : e≠f) (i j : J)
    (hei : b e∈L i) (hfi : b f∈L i) (hej : b e∈L j) (hfj : b f∈L j) : i=j := by
  classical
  by_contra hij
  let N : L i →ₗ[ℂ] L j := (L j).orthogonalProjection.toLinearMap.comp (L i).subtype
  let v : Fin 2 → L j := ![⟨b e,hej⟩,⟨b f,hfj⟩]
  have hv (k : Fin 2) : v k ∈ LinearMap.range N := by
    fin_cases k
    · exact ⟨⟨b e,hei⟩,Subtype.ext (Submodule.orthogonalProjection_eq_self_iff.mpr hej)⟩
    · exact ⟨⟨b f,hfi⟩,Subtype.ext (Submodule.orthogonalProjection_eq_self_iff.mpr hfj)⟩
  have hcomp : (L j).subtype ∘ v = (⇑b) ∘ (![e,f] : Fin 2 → F) := by
    ext k
    fin_cases k <;> rfl
  have hInj : Function.Injective (![e,f] : Fin 2 → F) := by
    intro p q hp
    fin_cases p <;> fin_cases q <;> simp_all
  have hlin := b.toBasis.linearIndependent.comp _ hInj
  have hlin' : LinearIndependent ℂ v := by
    apply LinearIndependent.of_comp (L j).subtype
    rw [hcomp]
    exact hlin
  have hFin := finrank_span_eq_card hlin'
  have H := Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr hv))
  have hBound := hCross i j hij
  change Module.finrank ℂ (LinearMap.range N)≤1 at hBound
  rw [hFin,Fintype.card_fin] at H
  omega
#print axioms actual_cross_rank_one_enforces_axis_pair_uniqueness

end PPTRank
