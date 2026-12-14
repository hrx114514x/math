import Suite.MatroidSaturatedDecomposition

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E : Type} [Fintype E] [DecidableEq E]

/-- Ordered version of the saturated decomposition: retain the actual
    monotone prefixes rather than only the resulting list of blocks. -/
theorem ordered_saturated_tight_chain (x : E → ℝ) (r : Finset E → ℕ)
    (A T : Finset E) (hAT : A ⊆ T) (hA : Tight x r A) (hT : Tight x r T) :
    ∃ n : ℕ, ∃ P : ℕ → Finset E, P 0 = A ∧ P n = T ∧ Monotone P ∧
      (∀ j, Tight x r (P j)) ∧
      (∀ j, n ≤ j → P j = T) ∧
      (∀ j, j < n → P (j+1) ≠ P j ∧
        ∀ X, Tight x r X → P j ⊆ X → X ⊆ P (j+1) → X = P j ∨ X = P (j+1)) := by
  classical
  suffices H : ∀ (N : ℕ) (A : Finset E), T.card-A.card = N → A ⊆ T → Tight x r A →
    ∃ n : ℕ, ∃ P : ℕ → Finset E, P 0 = A ∧ P n = T ∧ Monotone P ∧
      (∀ j, Tight x r (P j)) ∧ (∀ j, n ≤ j → P j = T) ∧
      (∀ j, j < n → P (j+1) ≠ P j ∧
        ∀ X, Tight x r X → P j ⊆ X → X ⊆ P (j+1) → X = P j ∨ X = P (j+1)) from H _ A rfl hAT hA
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro A hN hAT hA
    by_cases hEq : T = A
    · exact ⟨0,fun _ => A,rfl,hEq.symm,fun _ _ _ => Finset.Subset.rfl,fun _ => hA,
        fun _ _ => hEq.symm,fun j h => (Nat.not_lt_zero j h).elim⟩
    obtain ⟨B,hB,hAB,hBT,hNE,hGap⟩ := next_tight_exists x r A T hAT hEq hT
    have hCard : A.card < B.card := lt_of_le_of_ne (Finset.card_le_card hAB)
      (fun h => hNE (Finset.eq_of_subset_of_card_le hAB h.ge).symm)
    have hLess : T.card-B.card < N := by
      have h := Finset.card_le_card hBT
      omega
    obtain ⟨n,P,hP₀,hPn,hPmono,hPt,hPend,hPgap⟩ := ih _ hLess B rfl hBT hB
    let Q : ℕ → Finset E := fun j => match j with | 0 => A | j+1 => P j
    refine ⟨n+1,Q,rfl,hPn,?_,?_,?_,?_⟩
    · intro i j hij
      cases i with
      | zero =>
        cases j with
        | zero => exact Finset.Subset.rfl
        | succ j =>
          change A ⊆ P j
          exact hAB.trans (hP₀ ▸ hPmono (Nat.zero_le j))
      | succ i =>
        cases j with
        | zero => omega
        | succ j => exact hPmono (Nat.le_of_succ_le_succ hij)
    · intro j
      cases j with
      | zero => exact hA
      | succ j => exact hPt j
    · intro j hj
      cases j with
      | zero => omega
      | succ j => exact hPend j (by omega)
    · intro j hj
      cases j with
      | zero =>
        change P 0 ≠ A ∧ (∀ X, Tight x r X → A ⊆ X → X ⊆ P 0 → X = A ∨ X = P 0)
        rw [hP₀]
        exact ⟨hNE,hGap⟩
      | succ j => exact hPgap j (by omega)

#print axioms ordered_saturated_tight_chain
end
end MatroidBounds
