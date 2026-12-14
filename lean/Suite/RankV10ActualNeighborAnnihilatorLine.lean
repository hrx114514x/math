import Suite.RankV10ActualCrossedNormalLineProjectiveIncidenceIff
namespace PPTRank
open scoped InnerProductSpace
set_option maxHeartbeats 3400000
/-- If a corrected old first input gives zero pairing on a neighboring
fiber, its direction is in the corresponding true old projective line.
This supplies the previously explicit direction premise of the local
crossed-meeting step. -/
theorem actual_neighbor_fiber_annihilator_is_old_projective_line
    {A B E E' : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E') (g : CrossGram (fun a b => C a b) Cp)
    (e : Basis (Fin 3) ℂ A) (hE : Module.finrank ℂ E=Module.finrank ℂ B+1)
    (htwo : ∀ b : B, b≠0 → 2≤Module.finrank ℂ (LinearMap.range (C.flip b)))
    (hK : LinearMap.ker (C (e 0))≠⊥)
    (z a : A) (hz : z∉Submodule.span ℂ {e 0})
    (hRank : ‖(gramSpan C ⊤ (LinearMap.ker (C (e 0)))).orthogonalProjection.comp
      (gramSpan C ⊤ (LinearMap.ker (C z))).subtypeL‖≠0)
    (hang : ∀ b∈LinearMap.ker (C (e 0)), C a b∈(gramSpan C ⊤ (LinearMap.ker (C z)))ᗮ) :
    a∈Submodule.span ℂ ({e 0,z}:Set A) := by
  classical
  by_cases ha : a∈Submodule.span ℂ ({e 0}:Set A)
  · exact Submodule.span_mono (by simp) ha
  let K := LinearMap.ker (C (e 0))
  let X := gramSpan C ⊤ K
  let Y := gramSpan C ⊤ (LinearMap.ker (C z))
  let R := LinearMap.range (X.orthogonalProjection.toLinearMap.comp Y.subtype)
  let T (a : A) : K →ₗ[ℂ] X := ((C a).comp K.subtype).codRestrict X
    (fun b => Submodule.subset_span ⟨a,Submodule.mem_top,b,b.2,rfl⟩)
  have hr : R≠⊥ := by
    intro H
    have H' := LinearMap.range_eq_bot.mp H
    have H'' : X.orthogonalProjection.comp Y.subtypeL=0 := by
      apply ContinuousLinearMap.ext
      intro b
      exact DFunLike.congr_fun H' b
    exact hRank ((ContinuousLinearMap.opNorm_zero_iff _).mpr H'')
  have hR : R=(LinearMap.range (T z))ᗮ :=
    actual_nonzero_cross_projection_is_normal_to_slice C Cp g e hE htwo hK z hz hr
  have hL : LinearMap.range (T a)≤Rᗮ := by
    rintro _ ⟨b,rfl⟩
    apply (Submodule.mem_orthogonal' _ _).mpr
    rintro _ ⟨v,rfl⟩
    have H := (Submodule.mem_orthogonal' _ _).mp (hang b b.2) v v.2
    have H' := X.orthogonalProjection_inner_eq_zero (v:E) (C a b)
      (Submodule.subset_span ⟨a,Submodule.mem_top,b,b.2,rfl⟩)
    change ⟪(v:E)-(X.orthogonalProjection (v:E):E), C a b⟫_ℂ=0 at H'
    rw [inner_sub_left,sub_eq_zero] at H'
    change ⟪C a b,(X.orthogonalProjection (v:E):E)⟫_ℂ=0
    rw [←inner_conj_symm,←H',←inner_conj_symm,H,map_zero]
    exact map_zero _
  rw [hR,Submodule.orthogonal_orthogonal] at hL
  have hA : Module.finrank ℂ A=3 := by simpa using Module.finrank_eq_card_basis e
  have hInj (u : A) (hu : u∉Submodule.span ℂ {e 0}) : Function.Injective (T u) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro b hb
    exact Classical.byContradiction (fun h0 => by
      have b0 : (b:B)≠0 := fun H => h0 (Subtype.ext H)
      have hDim := first_zero_fiber_at_most_line_in_dimension_three C hA htwo (b:B) b0
      have hSub : Submodule.span ℂ {e 0}≤LinearMap.ker (C.flip (b:B)) :=
        (Submodule.span_singleton_le_iff_mem _ _).mpr b.2
      have hD := finrank_span_singleton (K:=ℂ) (e.ne_zero 0)
      have hEq := Submodule.eq_of_le_of_finrank_eq hSub
        (le_antisymm (Submodule.finrank_mono hSub) (hD.symm ▸ hDim))
      exact hu (hEq.symm ▸ (show u∈LinearMap.ker (C.flip (b:B)) from congrArg Subtype.val hb)))
  have hDim (u : A) (hu : u∉Submodule.span ℂ {e 0}) :
      Module.finrank ℂ (LinearMap.range (T u))=Module.finrank ℂ K :=
    (LinearEquiv.ofInjective (T u) (hInj u hu)).finrank_eq.symm
  have hEq := Submodule.eq_of_le_of_finrank_eq hL ((hDim a ha).trans (hDim z hz).symm)
  have hImage (u : A) : (LinearMap.range (T u)).map X.subtype=LinearMap.range ((C u).comp K.subtype) := by
    rw [←LinearMap.range_comp]
    rfl
  have H := congrArg (Submodule.map X.subtype) hEq
  rw [hImage,hImage] at H
  exact (actual_first_zero_fiber_direction_is_determined_by_image C hA htwo (e 0) z a
    (e.ne_zero 0) hz ha hK).mp H.symm
#print axioms actual_neighbor_fiber_annihilator_is_old_projective_line
end PPTRank
