import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

/-! A representation-independent version of the three-parallel-class
obstruction in `matroids_alt/remaining_obstruction.md`. -/
namespace MatroidTransversalObstruction

/-- If every label has positive marginal, the presentation has a neighbor
for each label. A pair of labels from the same class cannot use two different
neighbors, two classes cannot share a unique neighbor by unit capacity, and
three distinct classes cannot be matched at once in rank two. These requirements
are inconsistent. The label type can have arbitrary cardinality at least two. -/
theorem no_presentation {L R : Type} (a b : L) (hab : a ≠ b)
    (neighbor : Fin 3 → L → R → Prop)
    (nonempty : ∀ c l, ∃ r, neighbor c l r)
    (parallel : ∀ c l m r s, l ≠ m → neighbor c l r → neighbor c m s → r = s)
    (capacity : ∀ c d r, c ≠ d →
      (∀ l s, neighbor c l s → s = r) →
      (∀ l s, neighbor d l s → s = r) → False)
    (rank_two : ∀ r s t, neighbor 0 a r → neighbor 1 a s → neighbor 2 a t →
      r ≠ s → r ≠ t → s ≠ t → False) : False := by
  classical
  have hsingle (c : Fin 3) (r : R) (hr : neighbor c a r) :
      ∀ l s, neighbor c l s → s = r := by
    intro l s hs
    by_cases h : l = a
    · subst l
      obtain ⟨u, hu⟩ := nonempty c b
      exact (parallel c a b s u hab hs hu).trans (parallel c a b r u hab hr hu).symm
    · exact parallel c l a s r h hs hr
  obtain ⟨r, hr⟩ := nonempty 0 a
  obtain ⟨s, hs⟩ := nonempty 1 a
  obtain ⟨t, ht⟩ := nonempty 2 a
  refine rank_two r s t hr hs ht ?_ ?_ ?_
  · intro h; subst s
    exact capacity 0 1 r (by decide) (hsingle 0 r hr) (hsingle 1 r hs)
  · intro h; subst t
    exact capacity 0 2 r (by decide) (hsingle 0 r hr) (hsingle 2 r ht)
  · intro h; subst t
    exact capacity 1 2 s (by decide) (hsingle 1 s hs) (hsingle 2 s ht)

/-- The two class marginals that would be forced through one unit slot. -/
theorem shared_slot_overload : (1 : ℚ) < 2/3 + 2/3 := by norm_num

#print axioms no_presentation
end MatroidTransversalObstruction
