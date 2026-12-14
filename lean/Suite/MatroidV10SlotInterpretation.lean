import Suite.MatroidV10ClosureSlots

namespace MatroidBounds
open scoped BigOperators
noncomputable section
variable {E : Type} [DecidableEq E]

/-- For a genuine center-or-quotient fiber, any excessive load necessarily
    belongs to a real outside slot, with a representative and with no
    member in the original closure. -/
theorem overloaded_slot_is_outside
    (x : E → ℝ) (r : Finset E → ℕ)
    (hrank : ∀ F, rankLoad x F ≤ r F)
    (hm : ∀ ⦃A B⦄, A ⊆ B → r A ≤ r B)
    (hs : ∀ A B, r (A ∪ B) + r (A ∩ B) ≤ r A + r B)
    (hzero : r ∅ = 0) (S cover W : Finset E)
    (hcover : ∀ e ∈ cover, r (insert e S) = r S)
    (label : Sum E (Quotient (contractedParallel r S hm hs)))
    (center : ∀ p, label = Sum.inl p → r {p} = 1 ∧ ∀ e ∈ W, r {e,p} ≤ 1)
    (outside : ∀ L, label = Sum.inr L →
      ∀ e ∈ W, ∃ he, Quotient.mk (contractedParallel r S hm hs)
        (⟨e,he⟩ : {e : E // r (insert e S) = r S + 1}) = L)
    (hload : 1 < rankLoad x W) :
    Disjoint cover W ∧
      ∃ a : {e : E // r (insert e S) = r S + 1},
        ∀ e ∈ W, ∃ he, Quotient.mk (contractedParallel r S hm hs)
          (⟨e,he⟩ : {e : E // r (insert e S) = r S + 1}) =
          Quotient.mk (contractedParallel r S hm hs) a := by
  classical
  cases label with
  | inl p =>
    obtain ⟨hp,h⟩ := center p rfl
    have hpc : r (insert p ∅) = r ∅ + 1 := by simpa [hzero] using hp
    have hw : r (∅ ∪ W) ≤ r ∅ + 1 := rank_of_one_contracted_slot r ∅ hm hs p hpc W
      (fun e he => by simpa [hzero] using h e he)
    simp [hzero] at hw
    have hb := hrank W
    have hw' : (r W : ℝ) ≤ 1 := by exact_mod_cast hw
    exact (not_le_of_gt hload (hb.trans hw')).elim
  | inr L =>
    have hw : W.Nonempty := by
      by_contra h
      have hh : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      norm_num [hh,rankLoad] at hload
    obtain ⟨a,ha⟩ := hw
    obtain ⟨ha',hqa⟩ := outside L rfl a ha
    refine ⟨Finset.disjoint_left.mpr ?_,⟨⟨a,ha'⟩,?_⟩⟩
    · intro e hc he
      obtain ⟨hr,_⟩ := outside L rfl e he
      have hh := hcover e hc
      omega
    · intro e he
      obtain ⟨h,hq⟩ := outside L rfl e he
      exact ⟨h,hq.trans hqa.symm⟩

#print axioms overloaded_slot_is_outside
end
end MatroidBounds
