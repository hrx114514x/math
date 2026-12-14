import Suite.RankV10ActualBlockCofactorIdeal
import Suite.RankV10BinaryNormalCofactorLeading
import Suite.RankV10AffineJetTranslation
import Suite.RankV10MaximalMinorColumnChanges
import Suite.RankV10PencilAffineJetBudget

namespace PPTRank
open MvPolynomial
open scoped Matrix Polynomial
set_option maxHeartbeats 2400000

/-- Actual basis-adapted pencil blocks certify the exact leading-layer
condition in the original affine chart. Both invertible changes are
absorbed by the literal signed minor ideal; translation is undone. -/
theorem translated_clean_pencil_has_spanning_leading_layer
    {p k : ℕ} (A : Matrix (Fin (p+k+1)) (Fin (p+k)) (MvPolynomial (Fin 2) ℂ))
    (x : Fin 2 → ℂ)
    (L : Matrix (Fin (p+k+1)) (Fin (p+k+1)) (MvPolynomial (Fin 2) ℂ)) [Invertible L]
    (R : Matrix (Fin (p+k)) (Fin (p+k)) (MvPolynomial (Fin 2) ℂ)) [Invertible R]
    (P : Matrix (Fin p) (Fin p) (MvPolynomial (Fin 2) ℂ))
    (B : Matrix (Fin p) (Fin k) (MvPolynomial (Fin 2) ℂ))
    (C' : Matrix (Fin (k+1)) (Fin p) (MvPolynomial (Fin 2) ℂ))
    (U V : Matrix (Fin (k+1)) (Fin k) ℂ)
    (row : (Fin p ⊕ Fin (k+1)) ≃ Fin (p+k+1))
    (col : (Fin p ⊕ Fin k) ≃ Fin (p+k))
    (hAdapt : (L * A.map (affinePolynomialTranslation x) * R) =
      Matrix.reindex row col (Matrix.fromBlocks P B C' (homogeneousBinaryBlock U V)))
    (hP : ∀ i j, eval 0 (P i j-(1 : Matrix (Fin p) (Fin p) (MvPolynomial (Fin 2) ℂ)) i j) = 0)
    (hB : ∀ i j, eval 0 (B i j) = 0)
    (hC : ∀ i j, eval 0 (C' i j) = 0)
    (hLI : LinearIndependent ℂ (fun i j : Fin (k+1) =>
      (signedTallMaximalMinors (affinePolynomialPencil U V) j).coeff i)) :
    (affineJetPointIdeal x)^k ≤ signedMaximalMinorIdeal A ⊔ (affineJetPointIdeal x)^(k+1) := by
  classical
  let f := (affinePolynomialTranslation x).toRingHom
  let I := signedMaximalMinorIdeal A
  let m := affineJetPointIdeal (0 : Fin 2 → ℂ)
  have hD (i j) : homogeneousBinaryBlock U V i j ∈ m := by
    change eval 0 (homogeneousBinaryBlock U V i j) = 0
    simp [homogeneousBinaryBlock]
  have hJ : signedMaximalMinorIdeal (L * A.map f * R) = I.map f := by
    rw [maximal_minor_ideal_invariant_under_invertible_column_change,
      maximal_minor_ideal_invariant_under_invertible_row_change,
      map_signed_maximal_minor_ideal]
  have h1 := normal_block_cofactors_mem_full_minor_ideal_add_next_power m P B C'
    (homogeneousBinaryBlock U V) row col hP hB hC hD
  change L * A.map f * R = _ at hAdapt
  rw [← hAdapt] at h1
  dsimp only at h1
  rw [hJ] at h1
  have h2 := normal_cofactors_span_origin_leading_layer U V (I.map f) hLI h1
  have hm : (affineJetPointIdeal x).map f = m := affine_translation_maps_point_ideal_to_origin x
  have h3 : ((affineJetPointIdeal x)^k).map f ≤ (I ⊔ (affineJetPointIdeal x)^(k+1)).map f := by
    rw [Ideal.map_sup,Ideal.map_pow,Ideal.map_pow,hm]
    exact h2
  intro a ha
  have hfa := h3 (Ideal.mem_map_of_mem f ha)
  obtain ⟨b,hb,he⟩ := (Ideal.mem_map_iff_of_surjective f (affinePolynomialTranslation x).surjective).mp hfa
  exact ((affinePolynomialTranslation x).injective he) ▸ hb

#print axioms translated_clean_pencil_has_spanning_leading_layer
end PPTRank
