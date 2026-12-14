import Suite.RankV10ActualWeightedKoszulHomotopy
namespace PPTRank
open scoped BigOperators

private theorem koszulCount_erase_of_lt {I : Type*} [LinearOrder I]
    (s : Finset I) {i j : I} (hi : i∈s) (hij : i < j) :
    cechPrecedingCount (s.erase i) j+1=cechPrecedingCount s j := by
  classical
  unfold cechPrecedingCount
  have h : (s.erase i).filter (fun k => k < j)=(s.filter (fun k => k < j)).erase i := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_erase]
    tauto
  rw [h,Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hi,hij⟩)]

private theorem koszulCount_erase_of_not_lt {I : Type*} [LinearOrder I]
    (s : Finset I) {i j : I} (hij : ¬i < j) :
    cechPrecedingCount (s.erase i) j=cechPrecedingCount s j := by
  classical
  unfold cechPrecedingCount
  congr 1
  ext a
  simp only [Finset.mem_filter,Finset.mem_erase]
  constructor
  · rintro ⟨⟨_,ha⟩,h⟩
    exact ⟨ha,h⟩
  · rintro ⟨ha,h⟩
    exact ⟨⟨fun e => hij (e ▸ h),ha⟩,h⟩

/-- The weighted signed-subset model is an actual complex: the two
orientations of deleting any pair of different indices cancel. -/
theorem actual_weighted_koszul_differential_square_zero
    {I R : Type*} [LinearOrder I] [CommRing R] [NoZeroDivisors R] [CharZero R]
    (w : I→R) (c : Finset I→R) (s : Finset I) :
    weightedKoszulDifferential w (weightedKoszulDifferential w c) s=0 := by
  classical
  let f (i j : I) : R :=
    if i=j then 0 else
      (-1:R)^(cechPrecedingCount s i+cechPrecedingCount (s.erase i) j) *
        w i * w j * c ((s.erase i).erase j)
  have hswap (i j : I) (hi : i∈s) (hj : j∈s) : f i j= -(f j i) := by
    by_cases he : i=j
    · subst j
      simp [f]
    have hl (i j : I) (hi : i∈s) (hj : j∈s) (hlt : i < j) : f i j= -(f j i) := by
      have hA := koszulCount_erase_of_lt s hi hlt
      have hB := koszulCount_erase_of_not_lt s (not_lt.mpr hlt.le)
      have hC : cechPrecedingCount s j+cechPrecedingCount (s.erase j) i =
          cechPrecedingCount s i+cechPrecedingCount (s.erase i) j+1 := by omega
      simp only [f,if_neg hlt.ne,if_neg hlt.ne.symm,hC,pow_succ,mul_neg_one,neg_mul,neg_neg]
      have hErase : (s.erase i).erase j=(s.erase j).erase i := by
        ext a
        simp only [Finset.mem_erase]
        tauto
      rw [hErase]
      ring
    rcases lt_or_gt_of_ne he with h|h
    · exact hl i j hi hj h
    · rw [hl j i hj hi h,neg_neg]
  have hSum : weightedKoszulDifferential w (weightedKoszulDifferential w c) s =
      ∑ i∈s, ∑ j∈s, f i j := by
    unfold weightedKoszulDifferential
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    have h0 : f i i=0 := by simp [f]
    rw [←Finset.sum_erase_add s (f i) hi,h0,add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    have hne : i≠j := (Finset.mem_erase.mp hj).1.symm
    simp only [f,if_neg hne,pow_add]
    ring
  let T := ∑ i∈s, ∑ j∈s, f i j
  have hT : T = -T := by
    dsimp [T]
    rw [←Finset.sum_neg_distrib]
    have hEq : (∑ i∈s,∑ j∈s,f i j) = (∑ i∈s,∑ j∈s,-f j i) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Finset.sum_congr rfl (fun j hj => hswap i j hi hj)
    rw [hEq,Finset.sum_comm]
    simp only [Finset.sum_neg_distrib]
  have h2 : (2:R)*T=0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp hT
  rw [hSum]
  exact (mul_eq_zero.mp h2).resolve_left (by exact_mod_cast (show (2:ℕ)≠0 from by decide))

#print axioms actual_weighted_koszul_differential_square_zero
end PPTRank
