import Suite.MatroidV10Slots

namespace MatroidBounds
variable {E : Type} [DecidableEq E]

/-- Any finite subset of one real outside parallel class adds at most one
    rank, including when that class contains arbitrarily many clients. -/
theorem rank_of_one_contracted_slot (r : Finset E → ℕ) (S : Finset E)
    (hm : ∀ ⦃X Y⦄, X ⊆ Y → r X ≤ r Y)
    (hs : ∀ X Y, r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y)
    (a : E) (ha : r (insert a S) = r S + 1)
    (F : Finset E)
    (hF : ∀ e ∈ F, r (insert e (insert a S)) ≤ r S + 1) :
    r (S ∪ F) ≤ r S + 1 := by
  have hAux : r (insert a S ∪ F) ≤ r S + 1 := by
    induction F using Finset.induction_on with
    | empty => simpa [ha]
    | @insert e G _ ih =>
      have hG := ih (fun x hx => hF x (Finset.mem_insert_of_mem hx))
      have he := hF e (Finset.mem_insert_self _ _)
      let A := insert a S ∪ G
      let B := insert e (insert a S)
      have hL := hs A B
      have hi : r S + 1 ≤ r (A ∩ B) := by
        rw [← ha]
        apply hm
        intro x hx
        exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hx, Finset.mem_insert_of_mem hx⟩
      have hE : insert a S ∪ insert e G = A ∪ B := by
        ext x
        simp only [A,B,Finset.mem_insert,Finset.mem_union]
        tauto
      rw [hE]
      change r A ≤ r S + 1 at hG
      change r B ≤ r S + 1 at he
      omega
  refine (hm ?_).trans hAux
  intro x hx
  exact (Finset.mem_union.mp hx).elim
    (fun h => Finset.mem_union_left _ (Finset.mem_insert_of_mem h))
    (fun h => Finset.mem_union_right _ h)

theorem rank_of_actual_contracted_slot (r : Finset E → ℕ) (S : Finset E)
    (hm : ∀ ⦃X Y⦄, X ⊆ Y → r X ≤ r Y)
    (hs : ∀ X Y, r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y)
    (a : {e : E // r (insert e S) = r S + 1}) (F : Finset E)
    (hF : ∀ e ∈ F, ∃ he,
      Quotient.mk (contractedParallel r S hm hs) (⟨e,he⟩ : {e : E // r (insert e S) = r S + 1}) =
      Quotient.mk (contractedParallel r S hm hs) a) :
    r (S ∪ F) ≤ r S + 1 := by
  apply rank_of_one_contracted_slot r S hm hs a.val a.property F
  intro e he
  obtain ⟨h,hh⟩ := hF e he
  exact (contracted_slots_eq_iff r S hm hs ⟨e,h⟩ a).mp hh

#print axioms rank_of_one_contracted_slot
#print axioms rank_of_actual_contracted_slot
end MatroidBounds
