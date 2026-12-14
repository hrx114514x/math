import Suite.RankV10ExteriorSkewReconstruction
import Suite.RankV10ExteriorWedgePairOrthogonality
import Suite.RankV10ExteriorRankOneDeterminant
import Suite.RankV10ActualUpperWedgeCombination
namespace PPTRank
open scoped InnerProductSpace BigOperators
open Matrix
set_option maxHeartbeats 3400000
/-- The actual exterior-square identity reconstructed as the sum of
literal wedges of the orthogonal Gram projections. -/
theorem gram_actual_wedge_resolution_by_projected_vectors
    {E J : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (L : J → Submodule ℂ E)
    (hCross : ∀ i j, i ≠ j →
      Module.finrank ℂ (LinearMap.range ((L j).orthogonalProjection.toLinearMap.comp (L i).subtype)) ≤ 1)
    (hCount : (∑ i, (Module.finrank ℂ (L i)).choose 2) = (Module.finrank ℂ E).choose 2)
    (x y : E) :
    let e := stdOrthonormalBasis ℂ E
    let C (x : E) := fun i => e.repr x i
    coordinateWedge (C x) (C y)=
      ∑ j, coordinateWedge (C ((L j).orthogonalProjection x : E))
        (C ((L j).orthogonalProjection y : E)) := by
  classical
  dsimp only
  let e := stdOrthonormalBasis ℂ E
  let C (x : E) := fun i => e.repr x i
  let n (i : J) := Module.finrank ℂ (L i)
  let I := Fin (Module.finrank ℂ E)
  let b (j : J) := stdOrthonormalBasis ℂ (L j)
  let c (i : J) (a : Fin (n i)) : I → ℂ := C (b i a:E)
  have hp (x y : E) : coordinateHermitianPairing (C x) (C y)=⟪x,y⟫_ℂ := by
    unfold C
    rw [←e.repr.inner_map_map x y,EuclideanSpace.inner_eq_star_dotProduct]
    unfold coordinateHermitianPairing dotProduct
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  have hON (j : J) (a b' : Fin (n j)) : coordinateHermitianPairing (c j a) (c j b') =
      if a=b' then 1 else 0 := by
    rw [show coordinateHermitianPairing (c j a) (c j b') = _ from hp _ _]
    exact (orthonormal_iff_ite.mp (b j).orthonormal) a b'
  have hDet (i j : J) (hij : i ≠ j) (a b' : Fin (n i)) (p q : Fin (n j)) :
      coordinateHermitianPairing (c i a) (c j p) * coordinateHermitianPairing (c i b') (c j q) =
      coordinateHermitianPairing (c i a) (c j q) * coordinateHermitianPairing (c i b') (c j p) := by
    rw [show coordinateHermitianPairing (c i a) (c j p) = _ from hp _ _,
      show coordinateHermitianPairing (c i b') (c j q) = _ from hp _ _,
      show coordinateHermitianPairing (c i a) (c j q) = _ from hp _ _,
      show coordinateHermitianPairing (c i b') (c j p) = _ from hp _ _]
    exact rank_one_orthogonal_cross_projection_determinant_zero (L i) (L j) (hCross i j hij)
      (b i a) (b i b') (b j p) (b j q)
  have hP := actual_exterior_coordinate_partition n c hON hDet (by simpa [I,n] using hCount)
  have hPair := actual_exterior_coordinate_wedge_pairing_orthogonality n c hON hDet
  let G := Σ i, UpperPair (Fin (n i))
  let w (g : G) : skewCoordinateSubspace I :=
    ⟨coordinateWedge (c g.1 g.2.1.1) (c g.1 g.2.1.2),coordinate_wedge_mem_skew _ _⟩
  let z : skewCoordinateSubspace I := ⟨coordinateWedge (C x) (C y),coordinate_wedge_mem_skew _ _⟩
  have H := skew_coordinate_basis_reconstruction w hP.1 hP.2 hPair z
  have H' := congrArg Subtype.val H
  simp only [Submodule.coe_sum,Submodule.coe_smul] at H'
  have hProj (j : J) (v : E) :
      C ((L j).orthogonalProjection v:E)=∑ a, coordinateHermitianPairing (c j a) (C v) • c j a := by
    have hp' := (b j).orthogonalProjection_eq_sum v
    funext i
    let P := (PiLp.projₗ 2 (fun _ : I => ℂ) i).comp e.repr.toLinearEquiv.toLinearMap
    have H := congrArg (fun x : L j => P (x:E)) hp'
    change P ((L j).orthogonalProjection v:E) = P ((∑ a, ⟪(b j a:E),v⟫_ℂ • b j a : L j):E) at H
    simp only [Submodule.coe_sum,Submodule.coe_smul,map_sum,map_smul,smul_eq_mul] at H
    change C ((L j).orthogonalProjection v:E) i =
      (∑ a, coordinateHermitianPairing (c j a) (C v) • c j a) i
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,c,hp] using H
  change coordinateWedge (C x) (C y)=∑ j, coordinateWedge
    (C ((L j).orthogonalProjection x:E)) (C ((L j).orthogonalProjection y:E))
  change (∑ p : G, (coordinateHermitianPairing (w p : I×I → ℂ) (z : I×I → ℂ)/2) •
    (w p : I×I → ℂ))=coordinateWedge (C x) (C y) at H'
  rw [←H',Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  rw [hProj,hProj,actual_wedge_of_basis_combinations_upper_sum]
  apply Finset.sum_congr rfl
  intro p _
  change (coordinateHermitianPairing (coordinateWedge (c j p.1.1) (c j p.1.2))
    (coordinateWedge (C x) (C y))/2) • coordinateWedge (c j p.1.1) (c j p.1.2)=_
  rw [coordinate_wedge_pairing_is_twice_cross_determinant]
  congr 1
  ring
#print axioms gram_actual_wedge_resolution_by_projected_vectors
end PPTRank
