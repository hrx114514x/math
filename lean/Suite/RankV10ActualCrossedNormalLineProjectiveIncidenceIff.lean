import Suite.RankV10ActualNeighborAngle
import Suite.RankV10ActualSharedAxisHyperplane
import Suite.RankV10ActualCommutingOldNormalsOriginalGram
import Suite.RankV10ActualNonzeroCrossProjectionNormalSlice
import Suite.RankV10ActualProjectiveDirectionRange
namespace PPTRank
open scoped InnerProductSpace
set_option maxHeartbeats 4000000
/-- The actual original projective normal-line incidence law, not
a separate geometric assumption: two actual neighboring projected
lines coincide exactly when the first labels are projectively collinear. -/
theorem actual_crossed_normal_line_projective_incidence_iff
    {A B E E' : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E') (g : CrossGram (fun a b => C a b) Cp)
    (e : Basis (Fin 3) ℂ A)
    (hE : Module.finrank ℂ E = Module.finrank ℂ B+1)
    (htwo : ∀ b : B, b≠0 → 2≤Module.finrank ℂ (LinearMap.range (C.flip b)))
    (hK : LinearMap.ker (C (e 0))≠⊥)
    (z w : A) (hz : z∉Submodule.span ℂ {e 0}) (hw : w∉Submodule.span ℂ {e 0})
    (projZ : ‖(gramSpan C ⊤ (LinearMap.ker (C (e 0)))).orthogonalProjection.comp
      (gramSpan C ⊤ (LinearMap.ker (C z))).subtypeL‖≠0)
    (projW : ‖(gramSpan C ⊤ (LinearMap.ker (C (e 0)))).orthogonalProjection.comp
      (gramSpan C ⊤ (LinearMap.ker (C w))).subtypeL‖≠0) :
    let L (a : A) := gramSpan C ⊤ (LinearMap.ker (C a))
    projectedGramSubspace (L (e 0)) (L z)=projectedGramSubspace (L (e 0)) (L w) ↔
      w∈Submodule.span ℂ ({e 0,z}:Set A) := by
  classical
  dsimp only
  let K := LinearMap.ker (C (e 0))
  let L (a : A) := gramSpan C ⊤ (LinearMap.ker (C a))
  let X := L (e 0)
  let T (a : A) : K →ₗ[ℂ] X := ((C a).comp K.subtype).codRestrict X
    (fun b => Submodule.subset_span ⟨a,Submodule.mem_top,b,b.2,rfl⟩)
  let R (a : A) : Submodule ℂ X := LinearMap.range (X.orthogonalProjection.toLinearMap.comp (L a).subtype)
  have hR (a : A) (hh : ‖X.orthogonalProjection.comp (L a).subtypeL‖≠0) : R a≠⊥ := by
    intro H
    have H' := LinearMap.range_eq_bot.mp H
    have hz : X.orthogonalProjection.comp (L a).subtypeL=0 := by
      apply ContinuousLinearMap.ext
      intro b
      exact DFunLike.congr_fun H' b
    exact hh ((ContinuousLinearMap.opNorm_zero_iff _).mpr hz)
  have hOZ : R z=(LinearMap.range (T z))ᗮ :=
    actual_nonzero_cross_projection_is_normal_to_slice C Cp g e hE htwo hK z hz (hR z projZ)
  have hOW : R w=(LinearMap.range (T w))ᗮ :=
    actual_nonzero_cross_projection_is_normal_to_slice C Cp g e hE htwo hK w hw (hR w projW)
  have hP (a : A) : projectedGramSubspace X (L a)=(R a).map X.subtype := by
    ext v
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨X.orthogonalProjection y,⟨⟨y,hy⟩,rfl⟩,rfl⟩
    · rintro ⟨y,⟨u,rfl⟩,rfl⟩
      exact ⟨u.1,u.2,rfl⟩
  have hMap (a : A) :
      (LinearMap.range (T a)).map X.subtype=LinearMap.range ((C a).comp K.subtype) := by
    rw [←LinearMap.range_comp]
    rfl
  have hinj : Function.Injective (Submodule.map X.subtype) := Submodule.map_injective_of_injective Subtype.val_injective
  have hRange : projectedGramSubspace X (L z)=projectedGramSubspace X (L w) ↔
      LinearMap.range ((C z).comp K.subtype)=LinearMap.range ((C w).comp K.subtype) := by
    rw [hP,hP,←hMap,←hMap]
    change (R z).map X.subtype=(R w).map X.subtype ↔
      (LinearMap.range (T z)).map X.subtype=(LinearMap.range (T w)).map X.subtype
    rw [hOZ,hOW]
    constructor
    · intro he
      have H := congrArg Submodule.orthogonal (hinj he)
      rw [Submodule.orthogonal_orthogonal,Submodule.orthogonal_orthogonal] at H
      rw [H]
    · intro he
      rw [hinj he]
  have hA : Module.finrank ℂ A=3 := by simpa using Module.finrank_eq_card_basis e
  exact hRange.trans (actual_first_zero_fiber_direction_is_determined_by_image C hA htwo
    (e 0) z w (e.ne_zero 0) hz hw hK)
#print axioms actual_crossed_normal_line_projective_incidence_iff
end PPTRank
