import Suite.FKSGroupGainExternalReserve

namespace FKS
noncomputable section
set_option maxHeartbeats 700000

theorem gain_rank_excess_mono_right {i j k : ℕ} (hi : 2 ≤ i) (hij : i ≤ j) (hjk : j ≤ k) :
    rankExcess i j ≤ rankExcess i k := by
  let a := discount i
  let b := discount j
  let c := discount k
  have ha : 0 < a := div_pos one_pos (rankFactor_pos (by omega))
  have hb : 0 < b := div_pos one_pos (rankFactor_pos (by omega))
  have hc : 0 < c := div_pos one_pos (rankFactor_pos (by omega))
  have hba : b ≤ a := star_discount_le (by omega) hij
  have hcb : c ≤ b := star_discount_le (by omega) hjk
  have hbc : b*c ≤ a*a :=
    (mul_le_mul_of_nonneg_left (hcb.trans hba) hb.le).trans
      (mul_le_mul_of_nonneg_right hba ha.le)
  have H : (rankExcess i k-rankExcess i j)*(a*b*c)=(b-c)*(a*a-b*c) := by
    change (a/c+c/a-2-(a/b+b/a-2))*(a*b*c)=_
    field_simp [ne_of_gt ha,ne_of_gt hb,ne_of_gt hc]
    <;> ring
  have HN : 0 ≤ (rankExcess i k-rankExcess i j)*(a*b*c) := by
    rw [H]
    exact mul_nonneg (sub_nonneg.mpr hcb) (sub_nonneg.mpr hbc)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left HN (mul_pos (mul_pos ha hb) hc))

theorem gain_clean_J_reserve_ordered {i j : ℕ}
    (hi : 3 ≤ i) (hi4 : i ≤ 4) (hj : i < j) :
    (1/16:ℝ) < (99/100)*gainStaticRankReserve i j := by
  have HM : min i j ≠ 2 := by rw [min_eq_left hj.le]; omega
  rw [gainStaticRankReserve,if_neg HM]
  have Hcase : i=3 ∨ i=4 := by omega
  rcases Hcase with rfl|rfl
  · have H := gain_rank_excess_mono_right (i:=3) (j:=4) (k:=j)
      (by decide) (by decide) (show 4 ≤ j by omega)
    norm_num [rankExcess,discount,rankFactor] at H ⊢
    linarith only [H]
  · have H := gain_rank_excess_mono_right (i:=4) (j:=5) (k:=j)
      (by decide) (by decide) (show 5 ≤ j by omega)
    norm_num [rankExcess,discount,rankFactor] at H ⊢
    linarith only [H]

/-- The reduced reserve on any genuine J link is strictly greater
than the required 1/16, including either orientation. -/
theorem gain_clean_J_reserve {i j : ℕ}
    (hi : 3 ≤ i) (hj : 3 ≤ j) (hne : i ≠ j) (hSmall : i ≤ 4 ∨ j ≤ 4) :
    (1/16:ℝ) < (99/100)*gainStaticRankReserve i j := by
  rcases lt_or_gt_of_ne hne with H|H
  · exact gain_clean_J_reserve_ordered hi (by omega) H
  · rw [← gainStaticRankReserve_symm i j]
    exact gain_clean_J_reserve_ordered hj (by omega) H

theorem gain_two_high_reserve {j : ℕ} (hj : 5 ≤ j) :
    (1/21:ℝ) < (99/100)*gainStaticRankReserve 2 j := by
  have HM : min 2 j=2 := min_eq_left (by omega)
  rw [gainStaticRankReserve,if_pos HM]
  have H := gain_rank_excess_mono_right (i:=2) (j:=5) (k:=j) (by decide) (by decide) hj
  have H₀ : (11/70:ℝ) ≤ rankExcess 2 j-1 := by
    have Hex : rankExcess 2 5 = (81/70:ℝ) := by norm_num [rankExcess,discount,rankFactor]
    rw [Hex] at H
    linarith only [H]
  calc
    _ < (99/100)*(11/70:ℝ) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (H₀.trans (le_max_left _ _)) (by norm_num)

#print axioms gain_clean_J_reserve
#print axioms gain_two_high_reserve
end
end FKS
