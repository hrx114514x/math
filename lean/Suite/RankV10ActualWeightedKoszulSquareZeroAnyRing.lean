import Suite.RankV10ActualWeightedKoszulHomotopy
namespace PPTRank
open scoped BigOperators

/-- Cancellation of opposite ordered pairs without division by two;
valid in all characteristics and over non-domains. -/
theorem antisymmetric_double_finset_sum_zero {I R : Type*}
    [AddCommGroup R] (s : Finset I) (f : I→I→R)
    (diag : ∀ i∈s,f i i=0) (swap : ∀ i∈s,∀ j∈s,f i j= -f j i) :
    (∑ i∈s,∑ j∈s,f i j)=0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hdiag : ∀ i∈s,f i i=0 := fun i hi => diag i (Finset.mem_insert_of_mem hi)
    have hswap : ∀ i∈s,∀ j∈s,f i j= -f j i := fun i hi j hj =>
      swap i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    have h0 := ih hdiag hswap
    rw [Finset.sum_insert ha]
    simp_rw [Finset.sum_insert ha]
    rw [Finset.sum_add_distrib,diag a (Finset.mem_insert_self _ _),zero_add,h0,add_zero,
      ←Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro j hj
    rw [swap a (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj),neg_add_cancel]

private theorem koszulAnyCount_erase_of_lt {I : Type*} [LinearOrder I]
    (s : Finset I) {i j : I} (hi : i∈s) (hij : i < j) :
    cechPrecedingCount (s.erase i) j+1=cechPrecedingCount s j := by
  classical
  unfold cechPrecedingCount
  have h : (s.erase i).filter (fun k => k < j)=(s.filter (fun k => k < j)).erase i := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_erase]
    tauto
  rw [h,Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hi,hij⟩)]

private theorem koszulAnyCount_erase_of_not_lt {I : Type*} [LinearOrder I]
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
theorem actual_weighted_koszul_differential_square_zero_any_ring
    {I R : Type*} [LinearOrder I] [CommRing R]
    (w : I→R) (c : Finset I→R) (s : Finset I) :
    weightedKoszulDifferential w (weightedKoszulDifferential w c) s=0 := by
  classical
  let f (i j : I) : R :=
    if i=j then 0 else
      (-1:R)^(cechPrecedingCount s i+cechPrecedingCount (s.erase i) j) *
        w i * w j * c ((s.erase i).erase j)
  have hswapAny (i j : I) (hi : i∈s) (hj : j∈s) : f i j= -(f j i) := by
    by_cases he : i=j
    · subst j
      simp [f]
    have hl (i j : I) (hi : i∈s) (hj : j∈s) (hlt : i < j) : f i j= -(f j i) := by
      have hA := koszulAnyCount_erase_of_lt s hi hlt
      have hB := koszulAnyCount_erase_of_not_lt s (not_lt.mpr hlt.le)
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
  rw [hSum]
  exact antisymmetric_double_finset_sum_zero s f (fun i _ => by simp [f])
    (fun i hi j hj => hswapAny i j hi hj)

#print axioms actual_weighted_koszul_differential_square_zero_any_ring
end PPTRank
