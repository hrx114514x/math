import Suite.PrattV40QuantitativeLiteralLight
import Suite.PrattV40QuantitativeHistoryEntropy
import Suite.PrattV40QuantitativeActualProfileScales

namespace QuantitativePratt
open scoped BigOperators
open Filter Classical
noncomputable section

theorem sourceBandCost_on_finset (Q : Finset ℕ) (n : ℝ) (m : ℕ)
    (h : m.primeFactors ⊆ Q) :
    sourceBandCost n m =
      ∑ p ∈ Q.filter (fun p : ℕ => Real.sqrt (Real.log n) < (p:ℝ) ∧
        (p:ℝ) ≤ Real.exp (n^2)), (m.factorization p:ℝ)*Real.log p := by
  unfold sourceBandCost
  apply Finset.sum_subset (Finset.filter_subset_filter _ h)
  intro p hp hn
  have hn' : p ∉ m.primeFactors := fun hm =>
    hn (Finset.mem_filter.mpr ⟨hm,(Finset.mem_filter.mp hp).2⟩)
  rw [← Nat.support_factorization] at hn'
  have hz : m.factorization p = 0 := not_not.mp (fun hh => hn' (Finsupp.mem_support_iff.mpr hh))
  simp [hz]

theorem positive_wordMultiplier {w : List ℕ} (h : ∀ m ∈ w, 0 < m) :
    0 < Pratt.wordMultiplier w := by
  induction w with
  | nil => decide
  | cons m w ih =>
    exact Nat.mul_pos (h _ (List.mem_cons_self ..)) (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

theorem prime_support_wordMultiplier {Q : Finset ℕ} {w : List ℕ}
    (h : ∀ m ∈ w, m.primeFactors ⊆ Q) : (Pratt.wordMultiplier w).primeFactors ⊆ Q := by
  induction w with
  | nil => simp [Pratt.wordMultiplier]
  | cons m w ih =>
    intro p hp
    have ⟨hprime,hd,_⟩ := Nat.mem_primeFactors.mp hp
    rw [Pratt.wordMultiplier_cons, hprime.dvd_mul] at hd
    have hn := (Nat.mem_primeFactors.mp hp).2.2
    rw [Pratt.wordMultiplier_cons] at hn
    rcases hd with hm | hw
    · exact h _ (List.mem_cons_self ..) (Nat.mem_primeFactors.mpr
        ⟨hprime,hm,left_ne_zero_of_mul hn⟩)
    · exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
        (Nat.mem_primeFactors.mpr ⟨hprime,hw,right_ne_zero_of_mul hn⟩)

theorem log_wordMultiplier_eq_sum {w : List ℕ} (h : ∀ m ∈ w, 0 < m) :
    Real.log (Pratt.wordMultiplier w) = (w.map (fun m : ℕ => Real.log (m:ℝ))).sum := by
  induction w with
  | nil => simp [Pratt.wordMultiplier]
  | cons m w ih =>
    have hm := h m (List.mem_cons_self ..)
    have hw := fun a ha => h a (List.mem_cons_of_mem _ ha)
    rw [Pratt.wordMultiplier_cons,Nat.cast_mul,Real.log_mul
      (by exact_mod_cast hm.ne') (by exact_mod_cast (positive_wordMultiplier hw).ne')]
    exact congrArg (Real.log m + ·) (ih hw)

theorem band_wordMultiplier_eq_sum (Q : Finset ℕ) (n : ℝ) {w : List ℕ}
    (h : ∀ m ∈ w, 0 < m) (hq : ∀ m ∈ w, m.primeFactors ⊆ Q) :
    sourceBandCost n (Pratt.wordMultiplier w) = (w.map (sourceBandCost n)).sum := by
  induction w with
  | nil => simp [Pratt.wordMultiplier,sourceBandCost]
  | cons m w ih =>
    have hm := h m (List.mem_cons_self ..)
    have hw := fun a ha => h a (List.mem_cons_of_mem _ ha)
    have hmw := hq m (List.mem_cons_self ..)
    have hww := fun a ha => hq a (List.mem_cons_of_mem _ ha)
    change sourceBandCost n (Pratt.wordMultiplier (m::w)) =
      sourceBandCost n m + (w.map (sourceBandCost n)).sum
    rw [← ih hw hww]
    rw [sourceBandCost_on_finset Q n _ (prime_support_wordMultiplier hq),
      sourceBandCost_on_finset Q n _ hmw,
      sourceBandCost_on_finset Q n _ (prime_support_wordMultiplier hww),
      Pratt.wordMultiplier_cons, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rw [Nat.factorization_mul hm.ne' (positive_wordMultiplier hw).ne', Finsupp.add_apply,
      Nat.cast_add, add_mul]

#print axioms sourceBandCost_on_finset
#print axioms positive_wordMultiplier
#print axioms prime_support_wordMultiplier
#print axioms log_wordMultiplier_eq_sum
#print axioms band_wordMultiplier_eq_sum
end
end QuantitativePratt
