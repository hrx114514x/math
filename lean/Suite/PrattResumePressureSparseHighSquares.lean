import Suite.PrattResumePressureSparseInitialPowerCount

namespace Pratt

/-- The actual excluded terminal set is sufficient to remove square
occurrences along every high edge of the same checked prime word. -/
theorem pratt_sparse_high_word_square_free (X Y q : ℕ) (w : List ℕ)
    (W : cutoffPrimeWord 2 q w) (hY : Y≤q)
    (U : ∀ i≤w.length, readPrimePath q (w.take i)≤X)
    (bad : ∀ i≤w.length, readPrimePath q (w.take i)∉prattSparseBadPowerLabels X Y 2) :
    carWordSquareFreeEdges q w := by
  induction w generalizing q with
  | nil => trivial
  | cons m w ih =>
    let r := m*q+1
    have Q := (W.2 0 (by simp)).2
    have qP : q.Prime := by simpa [readPrimePath] using Q
    have H := (W.2 1 (by simp)).2
    have rP : r.Prime := by simpa [r,readPrimePath] using H
    have rr : r≤X := by simpa [r,readPrimePath] using U 1 (by simp)
    have R0 : r∉prattSparseBadPowerLabels X Y 2 := by
      simpa [r,readPrimePath] using bad 1 (by simp)
    refine ⟨?_,?_⟩
    · intro sq
      apply R0
      apply (prattSparseBadPowerLabel_exact rP.two_le rr (by decide : 1≤2)).mpr
      refine ⟨rP,q,hY,qP,?_⟩
      simpa [r] using sq
    have W' : cutoffPrimeWord 2 r w := by
      simpa [r,readPrimePath] using cutoffPrimeWord_suffix W 1 (by simp)
    have mr := Nat.mul_le_mul_right q (show 1≤m from W.1 _ List.mem_cons_self)
    rw [one_mul] at mr
    have rY : Y≤r := hY.trans (mr.trans (Nat.le_succ _))
    apply ih r W' rY
    · intro j hj
      simpa only [List.take_succ_cons,readPrimePath,r] using
        U (j+1) (by simpa only [List.length_cons] using Nat.succ_le_succ hj)
    · intro j hj
      simpa only [List.take_succ_cons,readPrimePath,r] using
        bad (j+1) (by simpa only [List.length_cons] using Nat.succ_le_succ hj)

/-- Actual q-adic terminal valuation is <k outside the manuscript's
initial integer exception, for any prime q in the high range. -/
theorem pratt_sparse_terminal_valuation_of_good_initial {X Y k q n : ℕ}
    (hn : 0<n) (hNX : n≤X) (hq : q.Prime) (hY : Y≤q) (hk : 1≤k)
    (hB : n∉prattSparseInitialBadPower X Y k) :
    n.factorization q<k := by
  classical
  by_contra! h
  have qD : q^k∣n := by
    have E := (Nat.pow_dvd_pow q h).trans (Nat.ordProj_dvd n q)
    exact E
  have H : q≤q^k := by simpa only [pow_one] using Nat.pow_le_pow_right hq.pos hk
  have qX := H.trans ((Nat.le_of_dvd hn qD).trans hNX)
  apply hB
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hn,hNX⟩,q,Finset.mem_Icc.mpr ⟨hY,qX⟩,hq,qD⟩

#print axioms pratt_sparse_high_word_square_free
#print axioms pratt_sparse_terminal_valuation_of_good_initial
end Pratt
