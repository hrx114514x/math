import Suite.RankV10ActualExteriorPartition
import Suite.RankV10ExteriorWedgePairOrthogonality
import Suite.RankV10ExteriorTightFrameCoordinates

namespace PPTRank
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 2500000

/-- The literal coordinate matrix of the tight-frame identity for
the Gram component projectors. -/
theorem gram_subspace_exterior_tight_coordinate_identity
    {E J : Type*} [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (L : J → Submodule ℂ E)
    (hCross : ∀ i j, i ≠ j →
      Module.finrank ℂ (LinearMap.range ((L j).orthogonalProjection.toLinearMap.comp (L i).subtype)) ≤ 1)
    (hCount : (∑ i, (Module.finrank ℂ (L i)).choose 2) = (Module.finrank ℂ E).choose 2) :
    ∀ i k : Fin (Module.finrank ℂ E),
      (∑ j, ((Module.finrank ℂ (L j):ℂ)-1) * ∑ a : Fin (Module.finrank ℂ (L j)),
        ((stdOrthonormalBasis ℂ E).repr ((stdOrthonormalBasis ℂ (L j) a : L j):E) i) *
          star ((stdOrthonormalBasis ℂ E).repr ((stdOrthonormalBasis ℂ (L j) a : L j):E) k)) =
      ((Module.finrank ℂ E:ℂ)-1) * (if i=k then 1 else 0) := by
  classical
  intro i k
  let n (i : J) := Module.finrank ℂ (L i)
  let I := Fin (Module.finrank ℂ E)
  let c (i : J) (a : Fin (n i)) : I → ℂ := fun k =>
    (stdOrthonormalBasis ℂ E).repr ((stdOrthonormalBasis ℂ (L i) a : L i):E) k
  have hp (x y : E) :
      coordinateHermitianPairing (fun k => (stdOrthonormalBasis ℂ E).repr x k)
        (fun k => (stdOrthonormalBasis ℂ E).repr y k) = inner (𝕜 := ℂ) x y := by
    rw [← (stdOrthonormalBasis ℂ E).repr.inner_map_map x y,EuclideanSpace.inner_eq_star_dotProduct]
    unfold coordinateHermitianPairing dotProduct
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  have hON (j : J) (a b : Fin (n j)) : coordinateHermitianPairing (c j a) (c j b) =
      if a=b then 1 else 0 := by
    rw [show coordinateHermitianPairing (c j a) (c j b) = _ from hp _ _]
    exact (orthonormal_iff_ite.mp (stdOrthonormalBasis ℂ (L j)).orthonormal) a b
  have hDet (i j : J) (hij : i ≠ j) (a b : Fin (n i)) (p q : Fin (n j)) :
      coordinateHermitianPairing (c i a) (c j p) * coordinateHermitianPairing (c i b) (c j q) =
      coordinateHermitianPairing (c i a) (c j q) * coordinateHermitianPairing (c i b) (c j p) := by
    rw [show coordinateHermitianPairing (c i a) (c j p) = _ from hp _ _,
      show coordinateHermitianPairing (c i b) (c j q) = _ from hp _ _,
      show coordinateHermitianPairing (c i a) (c j q) = _ from hp _ _,
      show coordinateHermitianPairing (c i b) (c j p) = _ from hp _ _]
    exact rank_one_orthogonal_cross_projection_determinant_zero (L i) (L j) (hCross i j hij)
      (stdOrthonormalBasis ℂ (L i) a) (stdOrthonormalBasis ℂ (L i) b)
      (stdOrthonormalBasis ℂ (L j) p) (stdOrthonormalBasis ℂ (L j) q)
  have hP := actual_exterior_coordinate_partition n c hON hDet (by simpa [I,n] using hCount)
  have hPair := actual_exterior_coordinate_wedge_pairing_orthogonality n c hON hDet
  have H := skew_projector_partition_yields_weighted_coordinate_identity n c hON
    ⟨hP.1,hP.2,hPair⟩ i k
  simpa only [I,c,n,Fintype.card_fin] using H

#print axioms gram_subspace_exterior_tight_coordinate_identity
end PPTRank
