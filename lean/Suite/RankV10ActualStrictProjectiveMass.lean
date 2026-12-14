import Suite.RankV10ActualProjectiveZeroLineNullityMassBound
import Suite.RankV10ActualSaturatedProjectiveCommonFunctional
import Suite.RankV10ActualFiberEqNormal
import Suite.RankV10ActualGramCrossNormOneIff
import Suite.RankV10ActualAxisExactProjectiveLineEquations
namespace PPTRank
open scoped InnerProductSpace BigOperators Classical
set_option maxHeartbeats 3700000
/-- Every original projective line has strictly submaximal nullity
mass for an old core with genuine strict crossed projectors. -/
theorem actual_strict_cross_norm_old_line_mass_lt_n
    {A B E E' J : Type*} [Fintype J]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : A→ₗ[ℂ] B→ₗ[ℂ] E) (Cp : A→B→E')
    (g : CrossGram (fun a b => C a b) Cp)
    (hA : Module.finrank ℂ A=3) (hE : Module.finrank ℂ E=Module.finrank ℂ B+1)
    (hn : 0<Module.finrank ℂ B)
    (htwo : ∀ b : B,b≠0 → 2≤Module.finrank ℂ (LinearMap.range (C.flip b)))
    (x : J→A) (hx : ∀ i,x i≠0)
    (hProjective : ∀ i j (a b : ℂ), a≠0 → b≠0 → a • x i=b • x j → i=j)
    (hAll : ∀ a,a≠0 → ¬Function.Injective (C a) → ∃ j,a∈Submodule.span ℂ {x j})
    (hK : ∀ j,LinearMap.ker (C (x j))≠⊥)
    (hSmall : ∀ j,Module.finrank ℂ (LinearMap.ker (C (x j)))<Module.finrank ℂ B)
    (hStrict : let L (j : J) := gramSpan C ⊤ (LinearMap.ker (C (x j)))
      ∀ i j, i≠j → ‖(L j).orthogonalProjection.comp (L i).subtypeL‖<1)
    (P : Submodule ℂ A) (hP : Module.finrank ℂ P=2) :
    (∑ i,if x i∈P then Module.finrank ℂ (LinearMap.ker (C (x i))) else 0)<Module.finrank ℂ B := by
  classical
  have cap := actual_finite_projective_zero_line_nullity_mass_bound C hE x hx hProjective hAll P hP
  rcases lt_or_eq_of_le cap with strict | eq
  · exact strict
  exfalso
  let k (j : J) := Module.finrank ℂ (LinearMap.ker (C (x j)))
  let L (j : J) := gramSpan C ⊤ (LinearMap.ker (C (x j)))
  obtain ⟨i,j,hij,hi,hj⟩ := positive_line_mass_with_small_weights_has_two_labels (fun j => x j∈P) k _ hn hSmall eq
  obtain ⟨f,hf,hPkill⟩ := actual_saturated_projective_line_gives_common_functional C hE x hx hProjective hAll P hP eq
  letI : CompleteSpace E := FiniteDimensional.complete ℂ E
  let F := f.toContinuousLinearMap
  let u := (InnerProductSpace.toDual ℂ E).symm F
  have hu : InnerProductSpace.toDual ℂ E u=F := (InnerProductSpace.toDual ℂ E).apply_symm_apply F
  have hu0 : u≠0 := by
    intro H
    apply hf
    ext z
    have hz := congrArg (fun l : E→L[ℂ] ℂ => l z) hu
    change ⟪u,z⟫_ℂ=f z at hz
    rw [H,inner_zero_left] at hz
    exact hz.symm
  have hp (i : J) (hi : x i∈P) : u∈L i := by
    change u∈gramSpan C ⊤ (LinearMap.ker (C (x i)))
    rw [actual_three_by_n_old_fiber_eq_normal C Cp g hA hE htwo (x i) (hx i) (hK i)]
    apply (Submodule.mem_orthogonal' _ _).mpr
    rintro _ ⟨b,rfl⟩
    have H := congrArg (fun l : E→L[ℂ] ℂ => l (C (x i) b)) hu
    change ⟪u,C (x i) b⟫_ℂ=f (C (x i) b) at H
    rw [H,hPkill (x i) hi b]
  letI : Nontrivial (L i) := ⟨⟨⟨u,hp i hi⟩,0,fun h => hu0 (congrArg Subtype.val h)⟩⟩
  have hEq := (gram_cross_projection_norm_one_iff_nonzero_common_axis (L i) (L j)).mpr ⟨u,hp i hi,hp j hj,hu0⟩
  exact (ne_of_lt (hStrict i j hij)) hEq
#print axioms actual_strict_cross_norm_old_line_mass_lt_n
end PPTRank
