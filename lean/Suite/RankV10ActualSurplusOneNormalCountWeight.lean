import Suite.RankV10ActualSharedAxisHyperplane
namespace PPTRank
open scoped InnerProductSpace
/-- Rank-(n+1) source pencil: the actual Gram normal dimension is the
actual slice nullity plus one, and a nonzero singular slice has nullity
strictly between zero and n. -/
theorem actual_surplus_one_normal_count_and_weight
    {B F : Type*} [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (n : ℕ) (hB : Module.finrank ℂ B=n) (hF : Module.finrank ℂ F=n+1)
    (P : B →ₗ[ℂ] F) (hP : P≠0) (hs : ¬ Function.Injective P) :
    Module.finrank ℂ ((LinearMap.range P)ᗮ)=Module.finrank ℂ (LinearMap.ker P)+1 ∧
      0<Module.finrank ℂ (LinearMap.ker P) ∧ Module.finrank ℂ (LinearMap.ker P)<n := by
  have H := P.finrank_range_add_finrank_ker
  have D := (LinearMap.range P).finrank_add_finrank_orthogonal
  have hp : 0<Module.finrank ℂ (LinearMap.range P) := by
    obtain ⟨x,hx⟩ : ∃ x, P x≠0 := by
      by_contra! Q
      exact hP (LinearMap.ext Q)
    exact Module.finrank_pos_iff.mpr ⟨⟨P x,⟨x,rfl⟩⟩,0,fun h => hx (congrArg Subtype.val h)⟩
  have hk : 0<Module.finrank ℂ (LinearMap.ker P) := by
    have H : LinearMap.ker P≠⊥ := fun h => hs (LinearMap.ker_eq_bot.mp h)
    letI : Nontrivial (LinearMap.ker P) := Submodule.nontrivial_iff_ne_bot.mpr H
    exact Module.finrank_pos
  omega
#print axioms actual_surplus_one_normal_count_and_weight
end PPTRank
