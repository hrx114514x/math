import Suite.PrattV40QuantitativeHistorySplit

namespace QuantitativePratt
open scoped BigOperators ENNReal
open Classical
noncomputable section

/-- Exact expectation after a deterministic split of the actual history;
the statistic may depend jointly on the prefix ending state and future. -/
theorem actual_history_split_indicator {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (m k : ℕ) (b : Pratt.PrattFKLState P)
    (E : ∀ x : SmoothHistory P hP k b,
      SmoothHistory P hP m (smoothHistoryEndpoint hP k b x) → Prop) :
    (∑' t : SmoothHistory P hP (m+k) b,
      let p := splitSmoothHistory hP m k b t
      if E p.1 p.2 then smoothHistoryWeight hP (m+k) b t else 0) =
    ∑' s : SmoothHistory P hP k b,
      smoothHistoryWeight hP k b s *
        ∑' t : SmoothHistory P hP m (smoothHistoryEndpoint hP k b s),
          if E s t then smoothHistoryWeight hP m (smoothHistoryEndpoint hP k b s) t else 0 := by
  let f (q : Σ x : SmoothHistory P hP k b,
    SmoothHistory P hP m (smoothHistoryEndpoint hP k b x)) :=
      if E q.1 q.2 then smoothHistoryWeight hP k b q.1 *
        smoothHistoryWeight hP m (smoothHistoryEndpoint hP k b q.1) q.2 else 0
  calc
    _ = ∑' t : SmoothHistory P hP (m+k) b, f (splitSmoothHistory hP m k b t) := by
      apply tsum_congr
      intro t
      exact if_congr Iff.rfl (splitSmoothHistory_weight_mul hP m k b t) rfl
    _ = ∑' q : Σ x : SmoothHistory P hP k b,
        SmoothHistory P hP m (smoothHistoryEndpoint hP k b x), f q :=
      (splitSmoothHistory hP m k b).tsum_eq f
    _ = _ := by
      rw [ENNReal.tsum_sigma']
      apply tsum_congr
      intro s
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro t
      dsimp only [f]
      split_ifs <;> simp

theorem actual_history_prefix_event_exact {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (m k : ℕ) (b : Pratt.PrattFKLState P) (E : SmoothHistory P hP k b → Prop) :
    (∑' t : SmoothHistory P hP (m+k) b,
      if E (splitSmoothHistory hP m k b t).1 then smoothHistoryWeight hP (m+k) b t else 0) =
    ∑' s : SmoothHistory P hP k b, if E s then smoothHistoryWeight hP k b s else 0 := by
  rw [actual_history_split_indicator hP m k b (fun x _ => E x)]
  apply tsum_congr
  intro t
  by_cases h : E t
  · simp only [h,if_true,smoothHistoryLaw_total,mul_one]
  · simp [h]

theorem actual_history_suffix_event_uniform {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (m k : ℕ) (b : Pratt.PrattFKLState P)
    (E : ∀ q : Pratt.PrattFKLState P, SmoothHistory P hP m q → Prop)
    (β : ℝ≥0∞)
    (hE : ∀ q, (∑' t, if E q t then smoothHistoryWeight hP m q t else 0) ≤ β) :
    (∑' t : SmoothHistory P hP (m+k) b,
      let p := splitSmoothHistory hP m k b t
      if E (smoothHistoryEndpoint hP k b p.1) p.2 then smoothHistoryWeight hP (m+k) b t else 0)
      ≤ β := by
  rw [actual_history_split_indicator hP m k b
    (fun x y => E (smoothHistoryEndpoint hP k b x) y)]
  calc
    _ ≤ ∑' t, smoothHistoryWeight hP k b t * β :=
      ENNReal.tsum_le_tsum (fun t => mul_le_mul_left' (hE _) _)
    _ = _ := by rw [ENNReal.tsum_mul_right,smoothHistoryLaw_total,one_mul]

/-- A countable event confined to the middle window has its own
uniform row bound. The actual initial state and the full deterministic
window lengths remain in the statement. -/
theorem actual_history_middle_countable_event {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (a l d : ℕ) (b : Pratt.PrattFKLState P)
    (E : ∀ q : Pratt.PrattFKLState P, SmoothHistory P hP l q → Prop) (β : ℝ≥0∞)
    (hE : ∀ q, (∑' t, if E q t then smoothHistoryWeight hP l q t else 0) ≤ β) :
    (∑' t : SmoothHistory P hP (d+(l+a)) b,
      let e := (splitSmoothHistory hP d (l+a) b t).1
      let p := splitSmoothHistory hP l a b e
      if E (smoothHistoryEndpoint hP a b p.1) p.2
      then smoothHistoryWeight hP (d+(l+a)) b t else 0) ≤ β := by
  let F (e : SmoothHistory P hP (l+a) b) :=
    let p := splitSmoothHistory hP l a b e
    E (smoothHistoryEndpoint hP a b p.1) p.2
  change (∑' t, if F (splitSmoothHistory hP d (l+a) b t).1
    then smoothHistoryWeight hP (d+(l+a)) b t else 0) ≤ β
  rw [actual_history_prefix_event_exact hP d (l+a) b F]
  exact actual_history_suffix_event_uniform hP l a b E β hE

#print axioms actual_history_split_indicator
#print axioms actual_history_prefix_event_exact
#print axioms actual_history_suffix_event_uniform
#print axioms actual_history_middle_countable_event
end
end QuantitativePratt

