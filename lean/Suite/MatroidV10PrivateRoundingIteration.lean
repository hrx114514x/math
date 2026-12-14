import Suite.MatroidV10PrivateMonomialLoss
open scoped BigOperators
namespace MatroidBounds
noncomputable section
attribute [local instance] Classical.propDecidable
variable {V G I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

/-- Finite global iteration for private_slots §1. Once a requirement
is released, the witness records its exact boundary snapshot. The only
remaining input is existence of the simultaneous local boundary move. -/
theorem private_rounding_boundary_iteration
    (valid integral : (V → ℝ) → Prop)
    (fixed : (V → ℝ) → V → Prop)
    (gvars : G → Finset V) (tight : (V → ℝ) → Finset I)
    (potential : G → (V → ℝ) → ℝ) (R : ℕ)
    (hInt : ∀ y,integral y → ∀ v,fixed y v)
    (hMove : ∀ y,valid y → ¬integral y → ∃ z,
      valid z ∧ tight y ⊂ tight z ∧
      (∀ v,fixed y v → fixed z v ∧ z v=y v) ∧
      ∀ g, R<((gvars g).filter (fun v => ¬fixed y v)).card →
        potential g y≤potential g z)
    (y : V → ℝ) (hy : valid y) :
    ∃ Y, valid Y ∧ integral Y ∧ (∀ v,fixed y v → Y v=y v) ∧
      ∀ g,∃ snap,valid snap ∧
        ((gvars g).filter (fun v => ¬fixed snap v)).card≤R ∧
        potential g y≤potential g snap ∧
        ∀ v,fixed snap v → Y v=snap v := by
  classical
  let P (n : ℕ) := ∀ y : V → ℝ, valid y → Fintype.card I-(tight y).card=n →
    ∃ Y, valid Y ∧ integral Y ∧ (∀ v,fixed y v → Y v=y v) ∧
      ∀ g,∃ snap,valid snap ∧
        ((gvars g).filter (fun v => ¬fixed snap v)).card≤R ∧
        potential g y≤potential g snap ∧
        ∀ v,fixed snap v → Y v=snap v
  have hP (n : ℕ) : P n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro y hy hn
      by_cases hint : integral y
      · refine ⟨y,hy,hint,fun _ _ => rfl,fun g => ⟨y,hy,?_,le_rfl,fun _ _ => rfl⟩⟩
        simp [hInt y hint]
      · obtain ⟨z,hz,ht,hFreeze,hMon⟩ := hMove y hy hint
        have hLtC := Finset.card_lt_card ht
        have hUC : (tight z).card≤Fintype.card I := Finset.card_le_univ _
        have hzLt : Fintype.card I-(tight z).card<n := by omega
        obtain ⟨Y,hY,hYi,hF,hs⟩ := ih _ hzLt z hz rfl
        have hFY (v : V) (hv : fixed y v) : Y v=y v :=
          (hF v (hFreeze v hv).1).trans (hFreeze v hv).2
        refine ⟨Y,hY,hYi,hFY,?_⟩
        intro g
        by_cases hSmall : ((gvars g).filter (fun v => ¬fixed y v)).card≤R
        · exact ⟨y,hy,hSmall,le_rfl,hFY⟩
        · obtain ⟨snap,hV,hCount,hGe,hFixed⟩ := hs g
          exact ⟨snap,hV,hCount,(hMon g (lt_of_not_ge hSmall)).trans hGe,hFixed⟩
  exact hP _ y hy rfl

#print axioms private_rounding_boundary_iteration
end
end MatroidBounds
