import Suite.PrattResumeActualRouteWords
import Suite.PrattResumePathCoefficients

namespace Pratt

/-- Multipliers ≥1 strictly increase successive actual labels. -/
theorem readPrimePath_lt_of_nonempty (q : ℕ) (w : List ℕ) (hn : w≠[])
    (hM : ∀ m∈w,0 < m) : q < readPrimePath q w := by
  induction w generalizing q with
  | nil => contradiction
  | cons m w ih =>
    have h : q < m*q+1 := by
      have Hl := Nat.mul_le_mul_right q (hM m (by simp))
      rw [Nat.one_mul] at Hl
      omega
    cases w with
    | nil => exact h
    | cons m' t =>
      exact h.trans (ih (m*q+1) (by simp) (fun x hx=>hM _ (List.mem_cons_of_mem _ hx)))

theorem primePath_strict_prefix_growth (q : ℕ) (w : List ℕ) (i j : ℕ)
    (hij : i < j) (hj : j ≤ w.length) (hM : ∀ m∈w,0 < m) :
    readPrimePath q (w.take i)<readPrimePath q (w.take j) := by
  let R := (w.take j).drop i
  have E : (w.take j).take i = w.take i := by rw [List.take_take,Nat.min_eq_left hij.le]
  have ET : w.take i++R=w.take j := by unfold R; rw [←E,List.take_append_drop]
  have Hn : R≠[] := by
    intro h
    have H := congrArg List.length h
    simp only [R,List.length_drop,List.length_take,Nat.min_eq_left hj,List.length_nil] at H
    omega
  rw [←ET,readPrimePath_append]
  exact readPrimePath_lt_of_nonempty _ _ Hn
    (fun m hm=> hM _ (List.mem_of_mem_take (List.mem_of_mem_drop hm)))

/-- Different words with distinct first multipliers supply disjoint
    non-root prime labels; includes prefixes of unequal lengths. -/
theorem pratt_distinct_first_actual_prefixes
    (Q q m n : ℕ) (A B : List ℕ) (i j : ℕ)
    (hq : 0 < q) (hmn : m≠n)
    (hi : 0 < i) (hj : 0 < j) (hAi : i ≤ (m::A).length) (hBj : j ≤ (n::B).length)
    (hA : ∀ k ≤ (m::A).length,Q < readPrimePath q ((m::A).take k) ∧
      readPrimePath q ((m::A).take k)≤Q*Q ∧ (readPrimePath q ((m::A).take k)).Prime)
    (hB : ∀ k ≤ (n::B).length,Q < readPrimePath q ((n::B).take k) ∧
      readPrimePath q ((n::B).take k)≤Q*Q ∧ (readPrimePath q ((n::B).take k)).Prime)
    (hM : ∀ x∈m::A,0 < x) (hN : ∀ x∈n::B,0 < x) :
    readPrimePath q ((m::A).take i)≠readPrimePath q ((n::B).take j) := by
  cases i with
  | zero => omega
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      have L (z : ℕ) (W : List ℕ) (s : ℕ) (hs : s+1 ≤ (z::W).length)
          (hW : ∀ k ≤ (z::W).length,Q < readPrimePath q ((z::W).take k) ∧
            readPrimePath q ((z::W).take k)≤Q*Q ∧ (readPrimePath q ((z::W).take k)).Prime)
          (hZ : ∀ x∈z::W,0 < x) :
          LabelledRoute (lowWindowPrimeLink Q) q (readPrimePath q (z::W.take s))
            (primePathTrace q (z::W.take s)) := by
        have H : z::W.take s=(z::W).take (s+1) := rfl
        rw [H]
        apply primePath_word_actual_route
        · intro k hk
          have hk' : k ≤ s+1 := by rw [List.length_take] at hk; omega
          rw [List.take_take,Nat.min_eq_left hk']
          exact hW _ (hk'.trans hs)
        · exact fun x hx=>hZ x (List.mem_of_mem_take hx)
      exact pratt_distinct_first_multipliers_no_merge Q q m n _ _ hq hmn
        (L m A i hAi hA hM) (L n B j hBj hB hN)

#print axioms primePath_strict_prefix_growth
#print axioms pratt_distinct_first_actual_prefixes
end Pratt
