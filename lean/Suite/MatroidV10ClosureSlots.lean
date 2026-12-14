import Suite.MatroidV10SlotCapacity
import Suite.MatroidV10Clipping

namespace MatroidBounds
variable {E D : Type} [DecidableEq E]

/-- Adding the closure before contracting does not change a rank increment. -/
theorem rank_union_closure_eq (r : Finset E → ℕ)
    (hm : ∀ ⦃X Y⦄, X ⊆ Y → r X ≤ r Y)
    (hs : ∀ X Y, r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y)
    (S C F : Finset E) (hSC : S ⊆ C) (hCC : r C = r S) :
    r (C ∪ F) = r (S ∪ F) := by
  have hu : C ∪ (S ∪ F) = C ∪ F := by
    ext e
    have h : e ∈ S → e ∈ C := fun he => hSC he
    simp only [Finset.mem_union]
    tauto
  have hi : r S ≤ r (C ∩ (S ∪ F)) := hm (fun e he =>
    Finset.mem_inter.mpr ⟨hSC he,Finset.mem_union_left _ he⟩)
  have h := hs C (S ∪ F)
  rw [hu,hCC] at h
  refine Nat.le_antisymm (by omega) (hm ?_)
  intro e he
  exact (Finset.mem_union.mp he).elim (fun h => Finset.mem_union_left _ (hSC h))
    (Finset.mem_union_right _)

/-- Closed under every color slot overload by the exact closure slack, using
    actual parallel quotient labels for each slot. -/
theorem actual_projected_overload_from_closure
    (x : E → ℝ) (r : Finset E → ℕ)
    (hx : ∀ X, rankLoad x X ≤ r X)
    (hm : ∀ ⦃X Y⦄, X ⊆ Y → r X ≤ r Y)
    (hs : ∀ X Y, r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y)
    (S C : Finset E) (hSC : S ⊆ C) (hCC : r C = r S)
    (T : Finset D) (slot : D → Finset E)
    (representative : D → {e : E // r (insert e S) = r S + 1})
    (hSlot : ∀ d ∈ T, ∀ e ∈ slot d, ∃ he,
      Quotient.mk (contractedParallel r S hm hs) (⟨e,he⟩ : {e : E // r (insert e S) = r S + 1}) =
      Quotient.mk (contractedParallel r S hm hs) (representative d))
    (hDisjoint : ∀ d ∈ T, Disjoint C (slot d))
    (hPairwise : Set.PairwiseDisjoint (↑T : Set D) slot)
    (hOverload : ∀ d ∈ T, 1 ≤ rankLoad x (slot d)) :
    (∑ d ∈ T, max 0 (rankLoad x (slot d)-1)) ≤ (r S : ℝ)-rankLoad x C := by
  have hunit (d : D) (hd : d ∈ T) : r (C ∪ slot d) ≤ r C + 1 := by
    rw [rank_union_closure_eq r hm hs S C _ hSC hCC,hCC]
    exact rank_of_actual_contracted_slot r S hm hs (representative d) _ (hSlot d hd)
  have h := projected_overload_clip x r hx hm hs C T slot hunit hDisjoint hPairwise
  rw [hCC] at h
  have hh : (∑ d ∈ T, max 0 (rankLoad x (slot d)-1)) =
      ∑ d ∈ T, (rankLoad x (slot d)-1) :=
    Finset.sum_congr rfl (fun d hd => max_eq_right (sub_nonneg.mpr (hOverload d hd)))
  rwa [hh]

#print axioms rank_union_closure_eq
#print axioms actual_projected_overload_from_closure
end MatroidBounds
