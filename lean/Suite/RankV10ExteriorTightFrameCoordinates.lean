import Suite.RankV10ExteriorPartialTraceCoordinates
import Suite.RankV10ExteriorSkewCompleteness
import Suite.RankV10UpperPairOrderedSum

namespace PPTRank
open scoped BigOperators
set_option maxHeartbeats 2600000

/-- Partial trace of the exact exterior-square projector partition:
the sum of the actual coordinate projectors, weighted by dim−1,
is (N−1) times the identity. -/
theorem skew_projector_partition_yields_weighted_coordinate_identity
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (n : J → ℕ) (v : ∀ j, Fin (n j) → I → ℂ)
    (hON : ∀ j a b, coordinateHermitianPairing (v j a) (v j b) = if a=b then 1 else 0)
    (hw : let P := Σ j, UpperPair (Fin (n j))
      let w (p : P) : skewCoordinateSubspace I :=
        ⟨coordinateWedge (v p.1 p.2.1.1) (v p.1 p.2.1.2),coordinate_wedge_mem_skew _ _⟩
      LinearIndependent ℂ w ∧ Submodule.span ℂ (Set.range w) = ⊤ ∧
      (∀ p q, coordinateHermitianPairing (w p : I × I → ℂ) (w q : I × I → ℂ) =
        if p=q then 2 else 0))
    (i k : I) :
    (∑ c, ((n c:ℂ)-1) * ∑ a, v c a i*star (v c a k)) =
      ((Fintype.card I:ℂ)-1) * (if i=k then 1 else 0) := by
  classical
  let P := Σ j, UpperPair (Fin (n j))
  let w (p : P) : skewCoordinateSubspace I :=
    ⟨coordinateWedge (v p.1 p.2.1.1) (v p.1 p.2.1.2),coordinate_wedge_mem_skew _ _⟩
  have hframe (c : J) :
      (∑ ab : UpperPair (Fin (n c)), ∑ j,
        coordinateWedge (v c ab.1.1) (v c ab.1.2) (i,j) *
          star (coordinateWedge (v c ab.1.1) (v c ab.1.2) (k,j))) =
      ((n c:ℂ)-1) * (∑ a, v c a i*star (v c a k)) := by
    let f (ab : Fin (n c) × Fin (n c)) :=
      ∑ j, coordinateWedge (v c ab.1) (v c ab.2) (i,j) *
        star (coordinateWedge (v c ab.1) (v c ab.2) (k,j))
    have hswap (a b : I → ℂ) (p : I×I) : coordinateWedge b a p = -coordinateWedge a b p := by
      unfold coordinateWedge
      ring
    have hs (ab : Fin (n c) × Fin (n c)) : f ab.swap = f ab := by
      obtain ⟨a,b⟩ := ab
      change (∑ j, coordinateWedge (v c b) (v c a) (i,j) *
        star (coordinateWedge (v c b) (v c a) (k,j))) = _
      apply Finset.sum_congr rfl
      intro j _
      rw [hswap (v c a) (v c b) (i,j),hswap (v c a) (v c b) (k,j),star_neg,neg_mul_neg]
    have hz (a : Fin (n c)) : f (a,a) = 0 := by simp [f,coordinateWedge]
    have htrace := coordinate_wedge_ordered_frame_partial_trace (n c) (v c) (hON c) i k
    change (∑ ab, f ab) = _ at htrace
    rw [sum_symmetric_zero_diag_eq_twice_upper_pair f hs hz] at htrace
    apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
    simpa only [mul_assoc] using htrace
  have hcomplete (j : I) := skew_coordinate_completeness_entries w hw.1 hw.2.1 hw.2.2 i j k j
  calc
    _ = ∑ c, ∑ ab : UpperPair (Fin (n c)), ∑ j,
      coordinateWedge (v c ab.1.1) (v c ab.1.2) (i,j) *
          star (coordinateWedge (v c ab.1.1) (v c ab.1.2) (k,j)) := by simp_rw [hframe]
    _ = ∑ p, ∑ j, (w p : I × I → ℂ) (i,j)*star ((w p : I × I → ℂ) (k,j)) := by
      rw [Fintype.sum_sigma]
    _ = ∑ j, ∑ p, (w p : I × I → ℂ) (i,j)*star ((w p : I × I → ℂ) (k,j)) := Finset.sum_comm
    _ = _ := by
      simp_rw [hcomplete]
      by_cases h : i=k
      · subst k
        simp [Finset.sum_sub_distrib,mul_ite,Finset.sum_ite_eq',Finset.sum_ite_eq,
          Finset.card_univ,nsmul_eq_mul]
      · simp [h,Finset.sum_sub_distrib,mul_ite,Finset.sum_ite_eq',Finset.sum_ite_eq]

#print axioms skew_projector_partition_yields_weighted_coordinate_identity
end PPTRank
