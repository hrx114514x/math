import Suite.RankV10ProjectedActualNormalBasis
import Suite.RankV10AffineChartAdaptedBasis
import Suite.RankV10AffinePencilLocalCleanAuto

namespace PPTRank
open MvPolynomial
open scoped InnerProductSpace Matrix
set_option maxHeartbeats 2400000

/-- The actual crossed-Gram old zeros are clean in the literal affine
maximal-minor scheme after every normal-preserving projection. -/
theorem crossed_gram_old_affine_zero_has_actual_clean_layer
    {A B E E' F : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (C : A →ₗ[ℂ] B →ₗ[ℂ] E) (Cp : A → B → E')
    (g : CrossGram (fun a b => C a b) Cp) (hA : Module.finrank ℂ A = 3)
    (Q : E →ₗ[ℂ] F) (hF : Module.finrank ℂ F = Module.finrank ℂ B+1)
    (htwo : ∀ b : B, b ≠ 0 → 2 ≤ Module.finrank ℂ (LinearMap.range (C.flip b)))
    (L : A →ₗ[ℂ] ℂ) (a₀ : A) (hL : L a₀ = 1)
    (d : (Fin 2 → ℂ) ≃ₗ[ℂ] LinearMap.ker L) (x : Fin 2 → ℂ)
    (hK : LinearMap.ker (C (a₀ + (d x : A))) ≠ ⊥)
    (hKeep : ∀ y, y ≠ 0 → C (a₀+(d x : A)) y = 0 →
      Disjoint (LinearMap.ker Q) (LinearMap.range
        (productBilinearDifferential C (a₀+(d x : A)) y))) :
    let n := Module.finrank ℂ B
    let k := Module.finrank ℂ (LinearMap.ker (Q.comp (C (a₀+(d x : A)))))
    let b := Module.finBasis ℂ B
    let f := Module.finBasisOfFinrankEq ℂ F hF
    let I := signedMaximalMinorIdeal (affineCoordinatePencil b f (Q.comp (C a₀))
      (Q.comp (C (d (Pi.single 0 1) : A))) (Q.comp (C (d (Pi.single 1 1) : A))))
    (affineJetPointIdeal x)^k ≤ I ⊔ (affineJetPointIdeal x)^(k+1) := by
  classical
  dsimp only
  let T := Q.comp (C a₀)
  let U := Q.comp (C (d (Pi.single 0 1) : A))
  let V := Q.comp (C (d (Pi.single 1 1) : A))
  obtain ⟨e,he₀,he₁,he₂⟩ := affine_chart_has_basis_at_each_point hA L a₀ hL d x
  have hTx : Q.comp (C (a₀+(d x : A))) = T+x 0 • U+x 1 • V := by
    apply LinearMap.ext
    intro y
    rw [affine_chart_direction_coordinates L d x]
    simp [T,U,V,map_add,map_smul]
    abel
  rw [hTx]
  change _ ≤ signedMaximalMinorIdeal (affineCoordinatePencil (Module.finBasis ℂ B)
    (Module.finBasisOfFinrankEq ℂ F hF) T U V) ⊔ _
  apply actual_affine_coordinate_pencil_has_clean_layer_from_normal_basis
  have hKe : LinearMap.ker (C (e 0)) ≠ ⊥ := he₀ ▸ hK
  have hKee : ∀ y, y ≠ 0 → C (e 0) y = 0 →
      Disjoint (LinearMap.ker Q) (LinearMap.range (productBilinearDifferential C (e 0) y)) := by
    rw [he₀]
    exact hKeep
  have hN := projected_actual_kernel_normal_cofactor_basis C Cp g Q hF e htwo hKe hKee
  rw [he₀,he₁,he₂,hTx] at hN
  exact hN

#print axioms crossed_gram_old_affine_zero_has_actual_clean_layer
end PPTRank
