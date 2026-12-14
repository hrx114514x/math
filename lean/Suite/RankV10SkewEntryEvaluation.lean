import Suite.RankV10ExteriorCoordinateDimension

namespace PPTRank
open scoped BigOperators
set_option maxHeartbeats 100000

private theorem coordinate_pair_single_right {P : Type*} [Fintype P] [DecidableEq P] (u : P → ℂ) (j : P) :
    coordinateHermitianPairing u (Pi.single j 1) = star (u j) := by
  unfold coordinateHermitianPairing
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [Pi.single_apply,hk]
  · simp

/-- Pairing with a coordinate wedge picks out twice the conjugate
of the corresponding entry of a literal skew vector. -/
theorem skew_pairing_with_two_coordinate_axes
    {I : Type*} [Fintype I] [DecidableEq I]
    (w : skewCoordinateSubspace I) (k l : I) :
    coordinateHermitianPairing (w : I × I → ℂ)
      (coordinateWedge (Pi.single k 1) (Pi.single l 1)) / 2 =
      star ((w : I × I → ℂ) (k,l)) := by
  have he : coordinateWedge (Pi.single k 1) (Pi.single l 1) =
      (Pi.single (k,l) 1 : I × I → ℂ) - Pi.single (l,k) 1 := by
    funext p
    obtain ⟨i,j⟩ := p
    have h (a b : I) :
        ((Pi.single a 1 : I → ℂ) i) * (Pi.single b 1 : I → ℂ) j =
          (Pi.single (a,b) 1 : I × I → ℂ) (i,j) := by
      by_cases hi : i=a <;> by_cases hj : j=b <;> simp [Pi.single_apply,hi,hj]
    change (Pi.single k 1 : I → ℂ) i * (Pi.single l 1 : I → ℂ) j -
      (Pi.single l 1 : I → ℂ) i * (Pi.single k 1 : I → ℂ) j = _
    rw [h,h]
    rfl
  have hs (a b : I×I → ℂ) :
      coordinateHermitianPairing (w : I×I → ℂ) (a-b) =
      coordinateHermitianPairing (w : I×I → ℂ) a - coordinateHermitianPairing (w : I×I → ℂ) b := by
    simp only [coordinateHermitianPairing,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  rw [he,hs,coordinate_pair_single_right,coordinate_pair_single_right,w.2 l k,star_neg,sub_neg_eq_add]
  ring

#print axioms skew_pairing_with_two_coordinate_axes
end PPTRank
