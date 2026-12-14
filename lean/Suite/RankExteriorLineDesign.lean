import Suite.RankExteriorIncidence

namespace PPTRank

/-- The finite counting step in exterior.tex; each line has three
distinguished points, with no shared pair between different lines. -/
theorem exterior_line_design_counts
    {L P : Type*} [Fintype L] [Fintype P] [DecidableEq P] [Nonempty P]
    (I : L → Finset P) (N : ℕ)
    (line_card : ∀ l, (I l).card = 3)
    (degree : ∀ p, (Finset.univ.filter fun l => p ∈ I l).card = N)
    (uniq : ∀ {l k p q}, l ≠ k → p ≠ q → p ∈ I l → q ∈ I l → p ∈ I k → q ∈ I k → False) :
    Fintype.card P * N = 3 * Fintype.card L ∧ 2*N+1 ≤ Fintype.card P := by
  classical
  constructor
  · have cL (l : L) :
        (∑ p : P, if p ∈ I l then (1 : ℕ) else 0) = 3 := by
      rw [Finset.sum_boole]
      have h : Finset.univ.filter (fun p => p ∈ I l) = I l := by ext p; simp
      rw [h, line_card] <;> norm_num
    have cP (p : P) :
        (∑ l : L, if p ∈ I l then (1 : ℕ) else 0) = N := by
      rw [Finset.sum_boole]
      exact degree p
    calc
      Fintype.card P * N = ∑ p : P, ∑ l : L, if p ∈ I l then (1 : ℕ) else 0 := by
        simp only [cP, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Nat.cast_id]
      _ = ∑ l : L, ∑ p : P, if p ∈ I l then (1 : ℕ) else 0 := Finset.sum_comm
      _ = 3 * Fintype.card L := by
        simp only [cL, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Nat.cast_id, mul_comm]
  · let p : P := Classical.choice inferInstance
    let s : Finset L := Finset.univ.filter fun l => p ∈ I l
    have hs : s.card = N := degree p
    have hmem {l : L} (hl : l ∈ s) : p ∈ I l := (Finset.mem_filter.mp hl).2
    have hdisj : s.toSet.PairwiseDisjoint (fun l => (I l).erase p) := by
      intro l hl k hk hne
      apply Finset.disjoint_left.mpr
      intro q hq he
      have hq' := Finset.mem_erase.mp hq
      have he' := Finset.mem_erase.mp he
      exact uniq hne hq'.1.symm (hmem hl) hq'.2 (hmem hk) he'.2
    let u := s.biUnion fun l => (I l).erase p
    have hu : u.card = 2*N := by
      change (s.biUnion fun l => (I l).erase p).card = 2*N
      rw [Finset.card_biUnion hdisj]
      calc
        (∑ l ∈ s, ((I l).erase p).card) = ∑ _l ∈ s, 2 := by
          apply Finset.sum_congr rfl
          intro l hl
          rw [Finset.card_erase_of_mem (hmem hl), line_card]
        _ = 2*N := by simp [hs, mul_comm]
    have hp : p ∉ u := by simp [u]
    have hbound := Finset.card_le_card (Finset.subset_univ (insert p u))
    rw [Finset.card_insert_of_not_mem hp, hu, Finset.card_univ] at hbound
    exact hbound

theorem exterior_line_design_impossible
    {L P : Type*} [Fintype L] [Fintype P] [DecidableEq P] [Nonempty P]
    (I : L → Finset P) (N d : ℕ) (hd : 2 ≤ d)
    (line_card : ∀ l, (I l).card = 3)
    (degree : ∀ p, (Finset.univ.filter fun l => p ∈ I l).card = N)
    (uniq : ∀ {l k p q}, l ≠ k → p ≠ q → p ∈ I l → q ∈ I l → p ∈ I k → q ∈ I k → False)
    (count_global : 5*Fintype.card L = (3*d+5).choose 4)
    (count_local : 5*N = (d+5).choose 4) : False := by
  obtain ⟨e,b⟩ := exterior_line_design_counts I N line_card degree uniq
  exact exterior_incidence_impossible d (Fintype.card L) N (Fintype.card P) hd
    count_global count_local e b

#print axioms exterior_line_design_counts
#print axioms exterior_line_design_impossible
end PPTRank
