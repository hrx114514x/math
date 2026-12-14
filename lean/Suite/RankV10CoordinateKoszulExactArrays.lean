import Suite.RankV10CoordinateKoszulShiftModel
namespace PPTRank
open scoped BigOperators

def coordKoszulUnshift {I : Type*} [DecidableEq I]
    (A s : Finset I) (a : I→ℤ) : I→ℤ :=
  fun i => a i-(if i∈s ∧ i∈A then 1 else 0)

theorem coordKoszulShift_rightInverse {I : Type*} [DecidableEq I]
    (A s : Finset I) (a : I→ℤ) : coordKoszulShift A s (coordKoszulUnshift A s a)=a := by
  funext i
  simp only [coordKoszulShift,coordKoszulUnshift]
  omega

theorem coordKoszulShift_leftInverse {I : Type*} [DecidableEq I]
    (A s : Finset I) (a : I→ℤ) : coordKoszulUnshift A s (coordKoszulShift A s a)=a := by
  funext i
  simp only [coordKoszulShift,coordKoszulUnshift]
  omega

/-- Actual normal-coordinate Koszul exactness below the number of
independent coordinates, in the signed polynomial coefficient-array
model before requiring finite coefficient support. -/
theorem coordinate_koszul_array_cycle_below_normal_rank_is_boundary
    {I R : Type*} [LinearOrder I] [CommRing R]
    (A : Finset I) (p : ℕ) (hp : p < A.card)
    (c : Finset I→(I→ℤ)→R)
    (nonneg : ∀ s a,(∃ i,a i < 0)→c s a=0)
    (degree : ∀ s a,s.card≠p→c s a=0)
    (closed : ∀ s a,coordinateKoszulCoefficientDifferential A c s a=0) :
    ∃ e : Finset I→(I→ℤ)→R,
      (∀ s a,(∃ i,a i < 0)→e s a=0) ∧
      (∀ s a,s.card+1≠p→e s a=0) ∧
      (∀ s a,e s a≠0→∃ u,c u (coordKoszulShift A u (coordKoszulUnshift A s a))≠0) ∧
      ∀ s a,coordinateKoszulCoefficientDifferential A e s a=c s a := by
  classical
  let good (a : I→ℤ) : Prop := ∃ i,i∈A ∧ 0≤a i
  let v (a : I→ℤ) (s : Finset I) : R := c s (coordKoszulShift A s a)
  let h (a : I→ℤ) (s : Finset I) : R :=
    if ha : good a then cechIncidenceToggle (Classical.choose ha) (v a) s else 0
  let e (s : Finset I) (a : I→ℤ) : R := h (coordKoszulUnshift A s a) s
  have hc (a : I→ℤ) (s : Finset I) :
      weightedKoszulDifferential (fun i => if i∈A then (1:R) else 0) (v a) s=0 := by
    exact (coordinate_koszul_coefficient_differential_shifted A c s a).symm.trans (closed s _)
  have hh (a : I→ℤ) (s : Finset I) :
      weightedKoszulDifferential (fun i => if i∈A then (1:R) else 0) (h a) s=v a s := by
    by_cases ha : good a
    · let k := Classical.choose ha
      have hk := (Classical.choose_spec ha).1
      have eq : h a=cechIncidenceToggle k (v a) := by
        funext u
        exact dif_pos ha
      have H := weighted_koszul_generator_is_null_homotopic k (fun i => if i∈A then (1:R) else 0) (v a) s
      have hZero : cechIncidenceToggle k
          (weightedKoszulDifferential (fun i => if i∈A then (1:R) else 0) (v a)) s=0 := by
        unfold cechIncidenceToggle
        split_ifs <;> simp [hc]
      rw [hZero,add_zero,if_pos hk,one_mul] at H
      rw [eq]
      exact H
    · have he : h a=0 := by
        funext u
        exact dif_neg ha
      have hV : v a s=0 := by
        by_cases hS : s.card=p
        · by_contra hNot
          exact ha (coordinate_koszul_cycle_below_genuine_generator_count_has_toggle A s a c
            (hS.symm ▸ hp) nonneg hNot)
        · exact degree s _ hS
      rw [he,hV]
      simp [weightedKoszulDifferential]
  refine ⟨e,?_,?_,?_,?_⟩
  · intro s a hn
    let b := coordKoszulUnshift A s a
    change h b s=0
    by_cases hb : good b
    · have H : h b s=cechIncidenceToggle (Classical.choose hb) (v b) s := dif_pos hb
      rw [H]
      unfold cechIncidenceToggle
      split_ifs with hk
      · rfl
      · obtain ⟨j,hj⟩ := hn
        let i := Classical.choose hb
        have hiA := (Classical.choose_spec hb).1
        have hiPos : 0≤b i := (Classical.choose_spec hb).2
        have hki : i∉s := hk
        have hji : j≠i := by
          intro H
          subst j
          have hh : b i=a i := by simp [b,coordKoszulUnshift,hki]
          omega
        have hNeg : coordKoszulShift A (insert i s) b j < 0 := by
          simp only [coordKoszulShift,Finset.mem_insert,hji,false_or,b,coordKoszulUnshift]
          omega
        have hV : v b (insert i s)=0 := nonneg _ _ ⟨j,hNeg⟩
        change (-1:R)^(cechPrecedingCount s i)*v b (insert i s)=0
        rw [hV,mul_zero]
    · exact dif_neg hb
  · intro s a hs
    let b := coordKoszulUnshift A s a
    change h b s=0
    by_cases hb : good b
    · have H : h b s=cechIncidenceToggle (Classical.choose hb) (v b) s := dif_pos hb
      rw [H]
      unfold cechIncidenceToggle
      split_ifs with hk
      · rfl
      · have hC : (insert (Classical.choose hb) s).card≠p := by
          rw [Finset.card_insert_of_not_mem hk]
          exact hs
        have hV : v b (insert (Classical.choose hb) s)=0 := degree _ _ hC
        rw [hV,mul_zero]
    · exact dif_neg hb
  · intro s a he
    let b := coordKoszulUnshift A s a
    change h b s≠0 at he
    by_cases hb : good b
    · let k := Classical.choose hb
      have H : h b s=cechIncidenceToggle k (v b) s := dif_pos hb
      rw [H] at he
      unfold cechIncidenceToggle at he
      by_cases hk : k∈s
      · rw [if_pos hk] at he
        exact (he rfl).elim
      · refine ⟨insert k s,?_⟩
        intro hz
        have hz' : v b (insert k s)=0 := hz
        rw [if_neg hk,hz',mul_zero] at he
        exact he rfl
    · have hz : h b s=0 := dif_neg hb
      exact (he hz).elim
  · intro s a
    let b := coordKoszulUnshift A s a
    have hB : coordKoszulShift A s b=a := coordKoszulShift_rightInverse A s a
    conv => lhs; rw [←hB]
    rw [coordinate_koszul_coefficient_differential_shifted]
    have hE (u : Finset I) : e u (coordKoszulShift A u b)=h b u := by
      change h (coordKoszulUnshift A u (coordKoszulShift A u b)) u=h b u
      rw [coordKoszulShift_leftInverse]
    simp_rw [hE]
    rw [hh]
    exact congrArg (c s) hB

#print axioms coordinate_koszul_array_cycle_below_normal_rank_is_boundary
end PPTRank
