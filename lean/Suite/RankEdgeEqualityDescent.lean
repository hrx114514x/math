import Suite.RankDescent

namespace PPTRank

/-- Equality in the sharp edge-state dimension bound forces every permitted
descent step to decrease surplus by one and dimension by two. -/
theorem edge_equality_step {P : ℕ → ℕ → Prop} {D m s m' s' : ℕ}
    (stop : ∀ n, P n 0 → n ≤ D)
    (step : ∀ n t, P n t → 0 < t →
      ∃ n' t', P n' t' ∧ CompressionStep n t n' t')
    (hm : m = D + 2 * s) (h' : P m' s')
    (hs : CompressionStep m s m' s') :
    s = s' + 1 ∧ m = m' + 2 ∧ m' = D + 2 * s' := by
  have hbound := descent_bound D stop step m' s' h'
  unfold CompressionStep at hs
  omega

/-- Compressions of each surplus along a saturated descent. In particular
taking t = 1 gives the old support of dimension D + 2 in rank-equality.tex. -/
theorem edge_equality_all_surpluses {P : ℕ → ℕ → Prop} {D : ℕ}
    (stop : ∀ n, P n 0 → n ≤ D)
    (step : ∀ n t, P n t → 0 < t →
      ∃ n' t', P n' t' ∧ CompressionStep n t n' t') :
    ∀ s, P (D + 2*s) s → ∀ t ≤ s, P (D + 2*t) t := by
  intro s
  induction s with
  | zero =>
    intro h t ht
    have he : t = 0 := by omega
    simpa [he] using h
  | succ s ih =>
    intro h t ht
    by_cases he : t = s+1
    · simpa [he] using h
    · obtain ⟨m',s',h',hs⟩ := step _ _ h (by omega)
      obtain ⟨hs',_,hm'⟩ := edge_equality_step stop step rfl h' hs
      have eq : s' = s := by omega
      rw [hm',eq] at h'
      exact ih h' t (by omega)

#print axioms edge_equality_step
#print axioms edge_equality_all_surpluses
end PPTRank
