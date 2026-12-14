import Suite.RankV10ActualCommutingOldNormalsOriginalGram
import Suite.RankV10ActualGramWedgePathsCommute
import Suite.RankV10ActualGramCrossNormOneIff
namespace PPTRank
open scoped Matrix BigOperators InnerProductSpace Classical
set_option maxHeartbeats 3600000
/-- Literal no-saturation conclusion for a product-free old core:
once the local neighbor rule of the normal-curve argument is available,
a norm-one overlap would force a nonzero product in the original Gram
matrix range. -/
theorem literal_product_free_old_core_strict_cross_projection_norm
    {A B F I : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [Fintype I] {n : ℕ} (hn : 0<n) (hA : Module.finrank ℂ A=3)
    (hF : Module.finrank ℂ F=n+1)
    (d : Basis (Fin 3) ℂ A) (e : Basis (Fin n) ℂ B)
    (C : A →ₗ[ℂ] B →ₗ[ℂ] F) (x : I → A) (hx : ∀ i, x i≠0)
    (hPairIndependent : ∀ i j, i≠j → LinearIndependent ℂ (![x i,x j] : Fin 2 → A))
    (L : I → Submodule ℂ F) (hNormal : ∀ i, L i=(LinearMap.range (C (x i)))ᗮ)
    (hK : ∀ i, Module.finrank ℂ (L i)=Module.finrank ℂ (LinearMap.ker (C (x i)))+1)
    (hPos : ∀ i, 0<Module.finrank ℂ (LinearMap.ker (C (x i))))
    (hSmall : ∀ i, Module.finrank ℂ (LinearMap.ker (C (x i)))<n)
    (hCross : ∀ i j, i≠j → Module.finrank ℂ
      (LinearMap.range ((L j).orthogonalProjection.toLinearMap.comp (L i).subtype))≤1)
    (hCount : (∑ i, (Module.finrank ℂ (L i)).choose 2)=(Module.finrank ℂ F).choose 2)
    (lineMass : ∀ P : Submodule ℂ A, Module.finrank ℂ P=2 →
      (∑ i, if x i∈P then Module.finrank ℂ (LinearMap.ker (C (x i))) else 0)≤n)
    (direction : ∀ k l m, k≠l → k≠m →
      projectedGramSubspace (L k) (L l)=projectedGramSubspace (L k) (L m) →
      x m∈Submodule.span ℂ ({x k,x l}:Set A))
    (hLocal : ∀ i j k, i≠j → i≠k →
      (∃ x∈L i, x∈L j ∧ x≠0) →
      (∃ x∈L i, ∃ y∈L k, ⟪x,y⟫_ℂ≠0) → ∃ x∈L i, x∈L k ∧ x≠0)
    (inj : ∃ x₀, Function.Injective (C x₀)) (full : gramSpan C ⊤ ⊤=⊤)
    (free : ∀ a : Fin 3 → ℂ, ∀ b : Fin n → ℂ,
      let v : Fin 3 × Fin n → ℂ := fun p => a p.1*b p.2
      v≠0 → v∉LinearMap.range
        (actualGramMatrix (fun p : Fin 3 × Fin n => C (d p.1) (e p.2))).mulVecLin) :
    ∀ i j, i≠j → ‖(L j).orthogonalProjection.comp (L i).subtypeL‖<1 := by
  classical
  intro i j hij
  have hBound := gram_cross_projection_norm_le_one (L i) (L j)
  rcases lt_or_eq_of_le hBound with h|h
  · exact h
  exfalso
  have hL (i : I) : 0<Module.finrank ℂ (L i) := by rw [hK]; omega
  letI : Nontrivial (L i) := Module.finrank_pos_iff.mp (hL i)
  have hAxis := (gram_cross_projection_norm_one_iff_nonzero_common_axis (L i) (L j)).mp h
  have hReach := actual_wedge_saturation_gram_neighbors_connected L hCross hCount hL i
  have hc := nonorthogonal_path_unit_propagation_forces_gram_projections_commute L
    hCross hLocal i j hij hAxis hReach
  obtain ⟨a,b,hz,hr⟩ := actual_commuting_old_normals_force_product_in_original_gram_range
    hn hA hF d e C x hx hPairIndependent L hNormal hK hPos hSmall hCross hCount lineMass
    direction hc inj full
  exact free a b hz hr
#print axioms literal_product_free_old_core_strict_cross_projection_norm
end PPTRank
