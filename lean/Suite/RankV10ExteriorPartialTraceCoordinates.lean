import Suite.RankV10ExteriorCoordinatePairing

namespace PPTRank
open scoped BigOperators
set_option maxHeartbeats 2200000

private theorem scalar_pair_factor {I : Type*} [Fintype I]
    (u v : I → ℂ) (a b : ℂ) :
    (∑ j, (a * u j) * (star (v j)*b)) = (a*b)*coordinateHermitianPairing v u := by
  unfold coordinateHermitianPairing
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Partial contraction on a single orthonormal wedge. For unequal
orthogonal directions only the two diagonal rank-one projectors
remain; the cross entries cancel exactly. -/
theorem coordinate_wedge_partial_trace_orthonormal_pair
    {I : Type*} [Fintype I] (u v : I → ℂ)
    (hu : coordinateHermitianPairing u u = 1)
    (hv : coordinateHermitianPairing v v = 1)
    (huv : coordinateHermitianPairing u v = 0)
    (hvu : coordinateHermitianPairing v u = 0) (i k : I) :
    (∑ j, coordinateWedge u v (i,j) * star (coordinateWedge u v (k,j))) =
      u i*star (u k) + v i*star (v k) := by
  simp only [coordinateWedge,star_sub,star_mul,sub_mul,mul_sub,Finset.sum_sub_distrib]
  simp only [scalar_pair_factor,hu,hv,huv,hvu,mul_one,mul_zero,sub_zero]
  ring

/-- One fixed orthonormal direction occurs on exactly dim−1 distinct
two-frame wedges in the ordered upper-triangular list, so the
component's partial trace is (dim−1) times its projection. -/
theorem coordinate_wedge_ordered_frame_partial_trace
    {I : Type*} [Fintype I] (n : ℕ) (u : Fin n → I → ℂ)
    (h : ∀ a b, coordinateHermitianPairing (u a) (u b) = if a=b then 1 else 0)
    (i k : I) :
    (∑ ab : Fin n × Fin n,
      ∑ j, coordinateWedge (u ab.1) (u ab.2) (i,j) *
        star (coordinateWedge (u ab.1) (u ab.2) (k,j))) =
      2 * ((n:ℂ)-1) * (∑ a, u a i*star (u a k)) := by
  classical
  let f (a : Fin n) := u a i*star (u a k)
  have he (ab : Fin n × Fin n) :
      (∑ j, coordinateWedge (u ab.1) (u ab.2) (i,j) *
        star (coordinateWedge (u ab.1) (u ab.2) (k,j))) =
        f ab.1+f ab.2-(if ab.1=ab.2 then 2*f ab.1 else 0) := by
    obtain ⟨a,b⟩ := ab
    by_cases hab : a=b
    · subst b
      simp [coordinateWedge,f]
      ring
    · rw [coordinate_wedge_partial_trace_orthonormal_pair]
      · simp [f,hab]
      · simp [h]
      · simp [h]
      · simp [h,hab]
      · simp [h,Ne.symm hab]
  simp_rw [he]
  rw [Fintype.sum_prod_type]
  have hx : (∑ a : Fin n, ∑ b : Fin n, (f a + f b - (if a=b then 2*f a else 0))) =
      ∑ a : Fin n, ((n:ℂ)*f a + (∑ b, f b) - 2*f a) := by
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq,Fintype.card_fin,nsmul_eq_mul]
  rw [hx]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,f]
  ring

#print axioms coordinate_wedge_partial_trace_orthonormal_pair
#print axioms coordinate_wedge_ordered_frame_partial_trace
end PPTRank
