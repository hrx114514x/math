import Suite.RankV10AffinePencilLocalClean

namespace PPTRank
open MvPolynomial
open scoped Matrix Polynomial
set_option maxHeartbeats 2100000

/-- The local clean leading theorem using ordinary full-sized bases;
the pivot size is forced by actual rank-nullity. -/
theorem actual_affine_coordinate_pencil_has_clean_layer_from_normal_basis
    {B F : Type*} [AddCommGroup B] [Module ℂ B] [AddCommGroup F] [Module ℂ F]
    [FiniteDimensional ℂ B] [FiniteDimensional ℂ F]
    {n : ℕ} (b₀ : Basis (Fin n) ℂ B) (f₀ : Basis (Fin (n+1)) ℂ F)
    (T U V : B →ₗ[ℂ] F) (x : Fin 2 → ℂ)
    (h : let tx := T + x 0 • U + x 1 • V
      let k := Module.finrank ℂ (LinearMap.ker tx)
      let S (W : B →ₗ[ℂ] F) := (LinearMap.range tx).mkQ.comp (W.comp (LinearMap.ker tx).subtype)
      ∃ (kb : Basis (Fin k) ℂ (LinearMap.ker tx))
        (qb : Basis (Fin (k+1)) ℂ (F ⧸ LinearMap.range tx)),
        LinearIndependent ℂ (fun i j : Fin (k+1) =>
          (signedTallMaximalMinors (affinePolynomialPencil (LinearMap.toMatrix kb qb (S U))
            (LinearMap.toMatrix kb qb (S V))) j).coeff i)) :
    let k := Module.finrank ℂ (LinearMap.ker (T + x 0 • U + x 1 • V))
    (affineJetPointIdeal x)^k ≤ signedMaximalMinorIdeal (affineCoordinatePencil b₀ f₀ T U V) ⊔
      (affineJetPointIdeal x)^(k+1) := by
  classical
  let tx := T + x 0 • U + x 1 • V
  let k := Module.finrank ℂ (LinearMap.ker tx)
  let p := Module.finrank ℂ (LinearMap.range tx)
  have hn : n = p+k := by
    have H := tx.finrank_range_add_finrank_ker
    rw [Module.finrank_eq_card_basis b₀,Fintype.card_fin] at H
    exact H.symm
  subst n
  obtain ⟨kb,qb,hLI⟩ := h
  let rb := Module.finBasis ℂ (LinearMap.range tx)
  exact actual_affine_coordinate_pencil_has_clean_leading_layer b₀ f₀ T U V x rb kb qb hLI

#print axioms actual_affine_coordinate_pencil_has_clean_layer_from_normal_basis
end PPTRank
