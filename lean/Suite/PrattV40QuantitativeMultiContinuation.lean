import Suite.PrattV40QuantitativeMultiPrefixBudget
import Suite.PrattV40QuantitativeSieveScales
import Suite.PrattV40QuantitativeLiteralContinuationProfiles

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators
noncomputable section

def SourceMultiContinuationBudget {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (k : ℕ) (b : Pratt.PrattFKLState P) (n eta : ℝ) (s : ℕ)
    (t : SmoothHistory P hP k b) : Prop :=
  let w := smoothHistoryWord hP k b t
  let f := fun m : ℕ => Real.log (m:ℝ)
  (w.map f).sum ≤ (Real.log n)^2 ∧
    (w.map (highPrimeCost (Real.sqrt (Real.log n)))).sum ≤ eta*Real.log n ∧
    8*Real.log n ≤ ((w.take s).map f).sum

theorem source_multi_continuation_implies_light {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (k : ℕ) (b : Pratt.PrattFKLState P) (n eta : ℝ) (s : ℕ) (hn : 0 < n)
    (t : SmoothHistory P hP k b) (h : SourceMultiContinuationBudget hP k b n eta s t) :
    SourceLightBudget hP k b n ((Real.log n)^2) (eta*Real.log n) t := by
  refine ⟨h.1,?_⟩
  apply le_trans _ h.2.1
  generalize smoothHistoryWord hP k b t = w
  induction w with
  | nil => rfl
  | cons m w ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (sourceBandCost_mono_high n n hn le_rfl m) ih

theorem actual_multi_continuation_product_log_at_least {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (h2 : 2 ∈ P) (k : ℕ) (b : Pratt.PrattFKLState P)
    (n eta : ℝ) (s j : ℕ) (t : SmoothHistory P hP k b)
    (h : SourceMultiContinuationBudget hP k b n eta s t) (hsj : s ≤ j) :
    8*Real.log n ≤ Real.log (Pratt.wordMultiplier ((smoothHistoryWord hP k b t).take j)) := by
  let w := smoothHistoryWord hP k b t
  have hw := smoothHistoryWord_all_ge_two hP h2 k b t
  have hs : (w.take s).Sublist (w.take j) := by
    have ht := List.take_sublist s (w.take j)
    rwa [List.take_take, min_eq_left hsj] at ht
  have h0 (a : ℕ) (ha : a ∈ w.take j) : 0 < a :=
    (by decide : 0<2).trans_le (hw a ((List.take_sublist _ _).subset ha))
  have hEL := log_wordMultiplier_eq_sum h0
  rw [hEL]
  apply h.2.2.trans
  exact sublist_nonnegative_map_sum (fun m : ℕ => Real.log (m:ℝ)) hs (fun m hm =>
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by have := h0 m hm; omega)))

theorem actual_multi_continuation_sieve_scale {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (h2 : 2 ∈ P) (k : ℕ) (b : Pratt.PrattFKLState P)
    (n nk eta : ℝ) (s j : ℕ) (t : SmoothHistory P hP k b)
    (h : SourceMultiContinuationBudget hP k b n eta s t) (hsj : s ≤ j)
    (hn : (2:ℝ)^14 ≤ n) (hnk : 0 < nk) (hlog : Real.log nk ≤ (5/4)*Real.log n) :
    2*(2*nk)^6 ≤ (Pratt.wordMultiplier ((smoothHistoryWord hP k b t).take j):ℕ) := by
  refine original_many_group_sieve_length n nk _ hn hnk ?_ hlog ?_
  · apply positive_wordMultiplier
    intro a ha
    exact (by decide : 0<2).trans_le (smoothHistoryWord_all_ge_two hP h2 k b t a
      ((List.take_sublist _ _).subset ha))
  · exact actual_multi_continuation_product_log_at_least hP h2 k b n eta s j t h hsj

#print axioms source_multi_continuation_implies_light
#print axioms actual_multi_continuation_product_log_at_least
#print axioms actual_multi_continuation_sieve_scale
end
end QuantitativePratt
