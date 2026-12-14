import Suite.MatroidV10Clipping

namespace MatroidBounds
open scoped BigOperators
variable {E D P : Type} [DecidableEq E]

/-- The common reduction is performed once across all groups. If each
    cleaned group obeys its intersecting bound, the exact total group
    budget pays only the aggregate slot overload. -/
theorem clipped_disjoint_group_budget (x : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    (T : Finset D) (slot : D → Finset E)
    (A : Finset P) (grp : P → Finset E)
    (hdis : Set.PairwiseDisjoint (↑A : Set P) grp)
    (hsub : ∀ d ∈ T, slot d ⊆ A.biUnion grp)
    (bound : ℝ)
    (hgroup : ∀ y : E → ℝ, (∀ e, 0 ≤ y e) →
      (∀ d ∈ T, rankLoad y (slot d) ≤ 1) →
      ∀ f ∈ A, rankLoad y (grp f) ≤ bound) :
    (∑ f ∈ A, rankLoad x (grp f)) ≤ (A.card : ℝ)*bound +
      ∑ d ∈ T, max 0 (rankLoad x (slot d)-1) := by
  classical
  obtain ⟨y,hy,_,hslots,hloss⟩ := clip_all_slots x hx (A.biUnion grp) T slot hsub
  have hY : ∑ f ∈ A, rankLoad y (grp f) ≤ (A.card : ℝ)*bound := by
    simpa only [Finset.sum_const,nsmul_eq_mul] using
      Finset.sum_le_sum (fun f hf => hgroup y hy hslots f hf)
  change (∑ e ∈ A.biUnion grp, x e) -
      (∑ e ∈ A.biUnion grp, y e) ≤ _ at hloss
  rw [Finset.sum_biUnion hdis,Finset.sum_biUnion hdis] at hloss
  change (∑ f ∈ A, rankLoad x (grp f)) - (∑ f ∈ A, rankLoad y (grp f)) ≤ _ at hloss
  linarith only [hloss,hY]

#print axioms clipped_disjoint_group_budget
end MatroidBounds
