import Mathlib.Tactic

namespace PPTRank
/-- The cost estimate in rank-bound.tex, Lemma 2. -/
def CompressionStep (d s d' s' : ℕ) : Prop :=
  d' < d ∧ s' < s ∧ d - d' ≤ (s - s') + 1

/-- Verifies the compression induction, assuming the geometric cost estimate
and the external-class estimate at zero surplus. -/
theorem descent_bound {P : ℕ → ℕ → Prop} (D : ℕ)
    (stop : ∀ m, P m 0 → m ≤ D)
    (step : ∀ m s, P m s → 0 < s →
      ∃ m' s', P m' s' ∧ CompressionStep m s m' s') :
    ∀ m s, P m s → m ≤ D + 2 * s := by
  suffices h : ∀ s m, P m s → m ≤ D + 2 * s by
    intro m s hm
    exact h s m hm
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro m hm
    by_cases hs : s = 0
    · subst s
      simpa using stop m hm
    · obtain ⟨m',s',h',hd,hrs,hcost⟩ := step m s hm (by omega)
      have hind := ih s' hrs m' h'
      omega

/-- Verifies the sharper final induction in rank-bound.tex, §4. The two stopping
bounds and the compression step are explicit inputs, not proved here. -/
theorem sharp_descent_bound {P : ℕ → ℕ → Prop} (D : ℕ)
    (stop01 : ∀ m s, P m s → s ≤ 1 → m ≤ D)
    (stop2 : ∀ m, P m 2 → m ≤ D + 2)
    (step : ∀ m s, P m s → 0 < s →
      ∃ m' s', P m' s' ∧ CompressionStep m s m' s') :
    ∀ m s, P m s → 2 ≤ s → m ≤ D + 2 * s - 2 := by
  suffices h : ∀ s m, P m s → 2 ≤ s → m ≤ D + 2 * s - 2 by
    intro m s hm hs
    exact h s m hm hs
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro m hm hs
    by_cases he : s = 2
    · subst s
      have := stop2 m hm
      omega
    · obtain ⟨m',s',h',hd,hrs,hcost⟩ := step m s hm (by omega)
      by_cases hs' : 2 ≤ s'
      · have hind := ih s' hrs m' h' hs'
        omega
      · have hstop := stop01 m' s' h' (by omega)
        omega

theorem three_d_bound {P : ℕ → ℕ → Prop} {a d : ℕ}
    (full : P a d) (stop : ∀ m, P m 0 → m ≤ d)
    (step : ∀ m s, P m s → 0 < s →
      ∃ m' s', P m' s' ∧ CompressionStep m s m' s') : a ≤ 3 * d := by
  have := descent_bound d stop step a d full
  omega

theorem sharp_three_d_bound {P : ℕ → ℕ → Prop} {a d : ℕ}
    (full : P a d) (hd : 2 ≤ d)
    (stop01 : ∀ m s, P m s → s ≤ 1 → m ≤ d)
    (stop2 : ∀ m, P m 2 → m ≤ d + 2)
    (step : ∀ m s, P m s → 0 < s →
      ∃ m' s', P m' s' ∧ CompressionStep m s m' s') : a ≤ 3 * d - 2 := by
  have := sharp_descent_bound d stop01 stop2 step a d full hd
  omega

theorem excludes_surplus_two {a : ℕ} (ha : 5 ≤ a)
    (h : a ≤ 3 * 2 - 2) : False := by omega

theorem excludes_surplus_three {a : ℕ} (ha : 8 ≤ a)
    (h : a ≤ 3 * 3 - 2) : False := by omega

/-- Integer form of the rounded-up surplus bound. -/
theorem rounded_surplus {a d : ℕ} (hd : 2 ≤ d) (h : a ≤ 3 * d - 2) : (a + 4) / 3 ≤ d := by
  omega

#print axioms three_d_bound
#print axioms sharp_three_d_bound
end PPTRank
