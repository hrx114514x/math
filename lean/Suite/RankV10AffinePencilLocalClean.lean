import Suite.RankV10ActualAffinePivotBlocks
import Suite.RankV10TranslatedPencilCleanLayer

namespace PPTRank
open MvPolynomial
open scoped Matrix Polynomial
set_option maxHeartbeats 2400000

private theorem affine_pencil_reindex_bases
    {B F I J I' J' : Type*} [AddCommGroup B] [Module ℂ B] [AddCommGroup F] [Module ℂ F]
    [Fintype I] [DecidableEq I] [Finite J] [Fintype I'] [DecidableEq I'] [Finite J']
    (b : Basis I ℂ B) (f : Basis J ℂ F) (c : I ≃ I') (r : J ≃ J')
    (T U V : B →ₗ[ℂ] F) :
    affineCoordinatePencil (b.reindex c) (f.reindex r) T U V =
      Matrix.reindex r c (affineCoordinatePencil b f T U V) := by
  apply Matrix.ext
  intro i j
  simp [affineCoordinatePencil,Matrix.reindex_apply,LinearMap.toMatrix_apply,
    Basis.repr_reindex,Basis.reindex_apply]

/-- A true affine slice has the local determinantal leading condition
from the actual normal maps; pivot blocks and all changes of indices
and coordinates are derived from this literal pencil. -/
theorem actual_affine_coordinate_pencil_has_clean_leading_layer
    {B F : Type*} [AddCommGroup B] [Module ℂ B] [AddCommGroup F] [Module ℂ F]
    {p k : ℕ} (b₀ : Basis (Fin (p+k)) ℂ B) (f₀ : Basis (Fin (p+k+1)) ℂ F)
    (T U V : B →ₗ[ℂ] F) (x : Fin 2 → ℂ)
    (rB : Basis (Fin p) ℂ (LinearMap.range (T + x 0 • U + x 1 • V)))
    (kB : Basis (Fin k) ℂ (LinearMap.ker (T + x 0 • U + x 1 • V)))
    (qB : Basis (Fin (k+1)) ℂ (F ⧸ LinearMap.range (T + x 0 • U + x 1 • V)))
    (hLI : let tx := T + x 0 • U + x 1 • V
      let S (W : B →ₗ[ℂ] F) := (LinearMap.range tx).mkQ.comp (W.comp (LinearMap.ker tx).subtype)
      LinearIndependent ℂ (fun i j : Fin (k+1) =>
        (signedTallMaximalMinors (affinePolynomialPencil (LinearMap.toMatrix kB qB (S U))
          (LinearMap.toMatrix kB qB (S V))) j).coeff i)) :
    (affineJetPointIdeal x)^k ≤ signedMaximalMinorIdeal (affineCoordinatePencil b₀ f₀ T U V) ⊔
      (affineJetPointIdeal x)^(k+1) := by
  classical
  let tx := T + x 0 • U + x 1 • V
  let S (W : B →ₗ[ℂ] F) := (LinearMap.range tx).mkQ.comp (W.comp (LinearMap.ker tx).subtype)
  let X := LinearMap.toMatrix kB qB (S U)
  let Y := LinearMap.toMatrix kB qB (S V)
  obtain ⟨b,f,P,B',C',he,hP,hB,hC⟩ := actual_affine_pencil_pivot_blocks tx U V rB kB qB
  let row : (Fin p ⊕ Fin (k+1)) ≃ Fin (p+k+1) := finSumFinEquiv
  let col : (Fin p ⊕ Fin k) ≃ Fin (p+k) := finSumFinEquiv
  let b' := b.reindex col
  let f' := f.reindex row
  let c : ℂ →+* MvPolynomial (Fin 2) ℂ := C
  let L := c.mapMatrix (f'.toMatrix f₀)
  let R := c.mapMatrix (b₀.toMatrix b')
  letI : Invertible (f'.toMatrix f₀) := f'.invertibleToMatrix f₀
  letI : Invertible (b₀.toMatrix b') := b₀.invertibleToMatrix b'
  letI : Invertible L := Invertible.map c.mapMatrix _
  letI : Invertible R := Invertible.map c.mapMatrix _
  have hAdapt :
      L * (affineCoordinatePencil b₀ f₀ T U V).map (affinePolynomialTranslation x) * R =
      Matrix.reindex row col (Matrix.fromBlocks P B' C' (homogeneousBinaryBlock X Y)) := by
    rw [affine_pencil_translate_input]
    change (f'.toMatrix f₀).map c * affineCoordinatePencil b₀ f₀ tx U V *
      (b₀.toMatrix b').map c = _
    rw [affine_pencil_change_bases]
    change affineCoordinatePencil (b.reindex col) (f.reindex row) tx U V = _
    rw [affine_pencil_reindex_bases,he]
  exact translated_clean_pencil_has_spanning_leading_layer _ x L R P B' C' X Y row col
    hAdapt hP hB hC hLI

#print axioms actual_affine_coordinate_pencil_has_clean_leading_layer
end PPTRank
