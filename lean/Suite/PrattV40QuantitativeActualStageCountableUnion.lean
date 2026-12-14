import Suite.PrattV40QuantitativeCountableWindow
import Suite.PrattV40QuantitativeGeometricTailAbsorb

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators ENNReal
noncomputable section

theorem ennreal_tsum_finite_commute {α I : Type*} (S : Finset I) (f : I → α → ℝ≥0∞) :
    (∑' x,∑ i ∈ S,f i x) = ∑ i ∈ S,∑' x,f i x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi,ENNReal.tsum_add,ih]

/-- Ordinary finite union bound on the countable true sample space;
used for residue clocks, never an independence assumption. -/
theorem countable_weighted_finite_union {α I : Type*} (S : Finset I) (w : α → ℝ≥0∞)
    (A : α → Prop) (E : I → α → Prop)
    (h : ∀ x, A x → ∃ i ∈ S,E i x) :
    (∑' x,if A x then w x else 0) ≤
      ∑ i ∈ S,∑' x,if E i x then w x else 0 := by
  rw [← ennreal_tsum_finite_commute]
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases ha : A x
  · obtain ⟨i,hi,hx⟩ := h x ha
    rw [if_pos ha]
    exact (if_pos hx).symm.le.trans (Finset.single_le_sum
      (f := fun j => if E j x then w x else 0) (fun _ _ => zero_le _) hi)
  · simp [ha]

/-- Actual §6 final numerical probability step. The low-new-cost event
is covered pathwise by an old-deficiency exception or one qualifying
residue clock. All masses are probabilities on the same actual path
space. No independence between the covering events is used. -/
theorem actual_stage_tail_two_clock_budgets (C c : ℝ) (hC : 0 ≤ C) (hc : 0 < c) :
    ∀ᶠ n : ℝ in atTop, ∀ (P : Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
      (h : ℕ) (b : Pratt.PrattFKLState P) (A : ℝ) (l : ℕ)
      (E D : SmoothHistory P hP h b → Prop)
      (K : ℕ → SmoothHistory P hP h b → Prop),
      n^5 ≤ h → 0 < A → A ≤ n^2 → 0 < l → (l:ℝ) ≤ n^2 →
      (∀ t, E t → D t ∨ ∃ i ∈ Finset.range l,K i t) →
      (∑' t,if D t then smoothHistoryWeight hP h b t else 0) ≤
        ENNReal.ofReal (C*Real.exp (-(c*(h:ℝ)/A))) →
      (∀ i < l,(∑' t,if K i t then smoothHistoryWeight hP h b t else 0) ≤
        ENNReal.ofReal (Real.exp (-(c*(h:ℝ)/l)))) →
      (∑' t,if E t then smoothHistoryWeight hP h b t else 0) ≤
        ENNReal.ofReal (Real.exp (-((h:ℝ)/n^5))) := by
  filter_upwards [geometric_stage_absorbs_both_tails C c hC hc] with n hStage
  intro P hP h b A l E D K hh hA hAN hl hLN hE hD hK
  let ρ := smoothHistoryWeight hP h b
  have hPoint (t : SmoothHistory P hP h b) :
      (if E t then ρ t else 0) ≤ (if D t then ρ t else 0) +
        (if ∃ i ∈ Finset.range l,K i t then ρ t else 0) := by
    by_cases he : E t
    · rcases hE t he with hd | hk
      · simp [he,hd]
      · simp only [if_pos he,if_pos hk]
        exact le_add_self
    · simp [he]
  refine (ENNReal.tsum_le_tsum hPoint).trans ?_
  rw [ENNReal.tsum_add]
  have hu := countable_weighted_finite_union (Finset.range l) ρ
    (fun t => ∃ i ∈ Finset.range l,K i t) K (fun _ h => h)
  have hk := hu.trans (Finset.sum_le_sum (fun i hi => hK i (Finset.mem_range.mp hi)))
  have hk' : (∑' t,if ∃ i ∈ Finset.range l,K i t then ρ t else 0) ≤
      ∑ i ∈ Finset.range l, ENNReal.ofReal (Real.exp (-(c*(h:ℝ)/l))) := by
    refine le_trans ?_ hk
    apply le_of_eq
    apply tsum_congr
    intro t
    by_cases ht : ∃ i ∈ Finset.range l,K i t
    · simp only [if_pos ht]
    · simp only [if_neg ht]
  apply (add_le_add hD hk').trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  exact hStage h A l hh hA hAN (by exact_mod_cast hl) hLN

#print axioms countable_weighted_finite_union
#print axioms actual_stage_tail_two_clock_budgets
end
end QuantitativePratt

