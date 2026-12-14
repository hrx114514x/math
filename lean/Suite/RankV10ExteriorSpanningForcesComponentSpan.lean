import Suite.RankV10ExteriorSkewReconstruction
import Suite.RankV10ExteriorWedgePairOrthogonality

namespace PPTRank
open scoped BigOperators
set_option maxHeartbeats 2500000

/-- A saturated exterior partition cannot leave a nonzero vector
orthogonal to every underlying component. This is the exact finite
coordinate argument for the old Gram-image spanning required by
the final rigidity cancellation. -/
theorem saturated_exterior_partition_no_common_orthogonal_vector
    {I J : Type*} [Fintype I] [LinearOrder I] [Fintype J]
    (hN : 2 ≤ Fintype.card I)
    (n : J → ℕ) (v : ∀ j, Fin (n j) → I → ℂ)
    (hON : ∀ j a b, coordinateHermitianPairing (v j a) (v j b) = if a=b then 1 else 0)
    (hCross : ∀ i j, i ≠ j → ∀ a b : Fin (n i), ∀ c d : Fin (n j),
      coordinateHermitianPairing (v i a) (v j c) * coordinateHermitianPairing (v i b) (v j d) =
      coordinateHermitianPairing (v i a) (v j d) * coordinateHermitianPairing (v i b) (v j c))
    (hCount : (∑ j, (n j).choose 2) = (Fintype.card I).choose 2)
    (u : I → ℂ)
    (hU : ∀ j a, coordinateHermitianPairing (v j a) u = 0) : u = 0 := by
  classical
  by_contra hu
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by by_contra! h; exact hu (funext h)
  letI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨j,hj⟩ := exists_ne i
  let b : I → ℂ := Pi.single j 1
  let z : skewCoordinateSubspace I := ⟨coordinateWedge u b,coordinate_wedge_mem_skew _ _⟩
  let P := Σ j, UpperPair (Fin (n j))
  let w (p : P) : skewCoordinateSubspace I :=
    ⟨coordinateWedge (v p.1 p.2.1.1) (v p.1 p.2.1.2),coordinate_wedge_mem_skew _ _⟩
  have H := actual_exterior_coordinate_partition n v hON hCross hCount
  have hPair := actual_exterior_coordinate_wedge_pairing_orthogonality n v hON hCross
  have h := skew_coordinate_basis_reconstruction w H.1 H.2 hPair z
  have hz (p : P) : coordinateHermitianPairing (w p : I×I → ℂ) (z : I×I → ℂ) = 0 := by
    dsimp only [w,z]
    rw [coordinate_wedge_pairing_is_twice_cross_determinant]
    simp [hU]
  simp only [hz,zero_div,zero_smul,Finset.sum_const_zero] at h
  have he := congrArg (fun q : skewCoordinateSubspace I => (q : I×I → ℂ) (i,j)) h.symm
  change coordinateWedge u b (i,j) = 0 at he
  simp [coordinateWedge,b,Pi.single_apply,Ne.symm hj] at he
  exact hi he

#print axioms saturated_exterior_partition_no_common_orthogonal_vector
end PPTRank
