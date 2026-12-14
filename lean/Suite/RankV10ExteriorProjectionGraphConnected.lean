import Suite.RankV10ExteriorSkewReconstruction
import Suite.RankV10ExteriorWedgePairOrthogonality

namespace PPTRank
open scoped BigOperators
set_option maxHeartbeats 2350000

/-- The component projection graph cannot split into two nonempty
orthogonal sides once the actual wedge spaces span the exterior
square. A mixed-component wedge would be nonzero and orthogonal
to the entire wedge basis. -/
theorem saturated_exterior_partition_forbids_orthogonal_component_cut
    {I J : Type*} [Fintype I] [LinearOrder I] [Fintype J]
    (n : J → ℕ) (v : ∀ j, Fin (n j) → I → ℂ)
    (hON : ∀ j a b, coordinateHermitianPairing (v j a) (v j b) = if a=b then 1 else 0)
    (hCross : ∀ i j, i ≠ j → ∀ a b : Fin (n i), ∀ c d : Fin (n j),
      coordinateHermitianPairing (v i a) (v j c) * coordinateHermitianPairing (v i b) (v j d) =
      coordinateHermitianPairing (v i a) (v j d) * coordinateHermitianPairing (v i b) (v j c))
    (hCount : (∑ j, (n j).choose 2) = (Fintype.card I).choose 2)
    (c : J → Bool)
    (hCut : ∀ i j, c i ≠ c j → ∀ a : Fin (n i), ∀ b : Fin (n j),
      coordinateHermitianPairing (v i a) (v j b)=0)
    (i j : J) (a : Fin (n i)) (b : Fin (n j)) :
    c i = c j := by
  classical
  by_contra hn
  let U := v i a
  let V := v j b
  let z : skewCoordinateSubspace I := ⟨coordinateWedge U V,coordinate_wedge_mem_skew _ _⟩
  let P := Σ j, UpperPair (Fin (n j))
  let w (p : P) : skewCoordinateSubspace I :=
    ⟨coordinateWedge (v p.1 p.2.1.1) (v p.1 p.2.1.2),coordinate_wedge_mem_skew _ _⟩
  have H := actual_exterior_coordinate_partition n v hON hCross hCount
  have hPair := actual_exterior_coordinate_wedge_pairing_orthogonality n v hON hCross
  have h := skew_coordinate_basis_reconstruction w H.1 H.2 hPair z
  have hz (p : P) : coordinateHermitianPairing (w p : I×I → ℂ) (z : I×I → ℂ) = 0 := by
    dsimp only [w,z,U,V]
    rw [coordinate_wedge_pairing_is_twice_cross_determinant]
    by_cases H : c p.1 = c i
    · have h' : c p.1 ≠ c j := fun h => hn (H.symm.trans h)
      simp [hCut _ _ h']
    · simp [hCut _ _ H]
  simp only [hz,zero_div,zero_smul,Finset.sum_const_zero] at h
  have H' := coordinate_wedge_pairing_is_twice_cross_determinant U V U V
  change coordinateHermitianPairing (z : I×I → ℂ) (z : I×I → ℂ) = _ at H'
  rw [← h] at H'
  have hzero : coordinateHermitianPairing (0 : I×I → ℂ) 0=0 := by simp [coordinateHermitianPairing]
  simp only [Submodule.coe_zero,hzero] at H'
  have hUU : coordinateHermitianPairing U U = 1 := by simp [U,hON]
  have hVV : coordinateHermitianPairing V V = 1 := by simp [V,hON]
  have hUV : coordinateHermitianPairing U V = 0 := hCut _ _ hn _ _
  have hVU : coordinateHermitianPairing V U = 0 := hCut _ _ (Ne.symm hn) _ _
  simp only [hUU,hVV,hUV,hVU,mul_one,mul_zero,sub_zero] at H'
  exact (by norm_num : (2:ℂ) ≠ 0) H'.symm

#print axioms saturated_exterior_partition_forbids_orthogonal_component_cut
end PPTRank
