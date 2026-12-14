import Suite.RankV10ExteriorCoordinatePartition
import Suite.RankV10ExteriorRankOneDeterminant
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace PPTRank
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 2400000

/-- Under the actual rank-one cross-projection and exact dimension
sum, orthonormal component bases yield the whole exterior-square
space of the Gram ambient space, in literal skew coordinates. -/
theorem gram_subspace_exterior_square_partition
    {E J : Type*} [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (L : J → Submodule ℂ E)
    (hCross : ∀ i j, i ≠ j →
      Module.finrank ℂ (LinearMap.range ((L j).orthogonalProjection.toLinearMap.comp (L i).subtype)) ≤ 1)
    (hCount : (∑ i, (Module.finrank ℂ (L i)).choose 2) = (Module.finrank ℂ E).choose 2) :
    let n (i : J) := Module.finrank ℂ (L i)
    let P := Σ i, UpperPair (Fin (n i))
    let I := Fin (Module.finrank ℂ E)
    let c (i : J) (a : Fin (n i)) : I → ℂ := fun k =>
      (stdOrthonormalBasis ℂ E).repr ((stdOrthonormalBasis ℂ (L i) a : L i):E) k
    let w (p : P) : skewCoordinateSubspace I :=
      ⟨coordinateWedge (c p.1 p.2.1.1) (c p.1 p.2.1.2),
        coordinate_wedge_mem_skew _ _⟩
    LinearIndependent ℂ w ∧ Submodule.span ℂ (Set.range w) = ⊤ := by
  classical
  dsimp only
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
  have ha := actual_exterior_coordinate_partition n c hON hDet (by simpa [I,n] using hCount)
  exact ha

#print axioms gram_subspace_exterior_square_partition
end PPTRank
