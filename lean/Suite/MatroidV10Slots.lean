import Suite.MatroidV10PairExchange

namespace MatroidBounds
variable {E : Type} [DecidableEq E]

/-- Parallel classes are an actual equivalence relation on nonloops of
    the contraction, with equality of the quotient labels iff the pair
    raises the original rank by at most one. -/
def contractedParallel (r : Finset E → ℕ) (S : Finset E)
    (hm : ∀ ⦃X Y⦄, X ⊆ Y → r X ≤ r Y)
    (hs : ∀ X Y, r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y) :
    Setoid {e : E // r (insert e S) = r S + 1} where
  r e g := r (insert e.val (insert g.val S)) ≤ r S + 1
  iseqv := by
    constructor
    · intro e
      simpa using e.property.le
    · intro e g h
      rw [Finset.insert_comm]
      exact h
    · intro e g f heg hgf
      let A := insert e.val (insert g.val S)
      let B := insert g.val (insert f.val S)
      have hI : r S + 1 ≤ r (A ∩ B) := by
        rw [← g.property]
        apply hm
        intro x hx
        simp only [Finset.mem_inter, A, B, Finset.mem_insert] at hx ⊢
        tauto
      have hU : r (insert e.val (insert f.val S)) ≤ r (A ∪ B) := by
        apply hm
        intro x hx
        simp only [Finset.mem_union, A, B, Finset.mem_insert] at hx ⊢
        tauto
      have h := hs A B
      change r A ≤ r S + 1 at heg
      change r B ≤ r S + 1 at hgf
      omega

theorem contracted_slots_eq_iff (r : Finset E → ℕ) (S : Finset E)
    (hm : ∀ ⦃X Y⦄, X ⊆ Y → r X ≤ r Y)
    (hs : ∀ X Y, r (X ∪ Y) + r (X ∩ Y) ≤ r X + r Y)
    (e g : {e : E // r (insert e S) = r S + 1}) :
    Quotient.mk (contractedParallel r S hm hs) e =
      Quotient.mk (contractedParallel r S hm hs) g ↔
        r (insert e.val (insert g.val S)) ≤ r S + 1 :=
  ⟨fun h => @Quotient.exact _ (contractedParallel r S hm hs) _ _ h,
   fun h => @Quotient.sound _ (contractedParallel r S hm hs) _ _ h⟩

/-- Clients of a common pivot with distinct blocking colors must share
    a genuine outside parallel slot in some remaining color. -/
theorem distinct_blocker_clients_share_outside_slot {C : Type}
    (r : C → Finset E → ℕ) (q : E → ℝ)
    (hm : ∀ c, ∀ ⦃A B⦄, A ⊆ B → r c A ≤ r c B)
    (hs : ∀ c A B, r c (A ∪ B) + r c (A ∩ B) ≤ r c A + r c B)
    (hcard : ∀ c X, r c X ≤ X.card)
    (hstep : ∀ c X e, r c (insert e X) ≤ r c X + 1)
    (S : Finset E) (f e g : E) (i j : C) (hij : i ≠ j)
    (hf : f ∈ S) (he : e ∉ S) (hg : g ∉ S) (heg : e ≠ g)
    (hS : ∀ c, r c S = S.card)
    (hi : r i {f} = 1 ∧ r i {e} = 1 ∧ r i {f,e} ≤ 1)
    (hj : r j {f} = 1 ∧ r j {g} = 1 ∧ r j {f,g} ≤ 1)
    (heFree : ∀ c, c ≠ i → r c (insert e S) = r c S + 1)
    (hgFree : ∀ c, c ≠ j → r c (insert g S) = r c S + 1)
    (hprice : q f < q e + q g)
    (hopt : ∀ T : Finset E, (∀ c, r c T = T.card) → rankLoad q T ≤ rankLoad q S) :
    ∃ (c : C) (hci : c ≠ i) (hcj : c ≠ j),
      Quotient.mk (contractedParallel (r c) S (hm c) (hs c)) ⟨e,heFree c hci⟩ =
      Quotient.mk (contractedParallel (r c) S (hm c) (hs c)) ⟨g,hgFree c hcj⟩ := by
  have hi' := (hgFree i hij).trans (congrArg (· + 1) (hS i))
  have hj' := (heFree j (Ne.symm hij)).trans (congrArg (· + 1) (hS j))
  obtain ⟨c,hci,hcj,h⟩ := distinct_blockers_cannot_both_clear_other_colors
    r q hm hs hcard hstep S f e g i j hij hf he hg heg
      ⟨hi.1,hi.2.1,hi.2.2,hi'⟩ ⟨hj.1,hj.2.1,hj.2.2,hj'⟩ hprice hopt
  refine ⟨c,hci,hcj,(contracted_slots_eq_iff _ _ _ _ _ _).2 ?_⟩
  change r c (insert e (insert g S)) ≤ r c S + 1
  rw [hS c]
  omega

#print axioms distinct_blocker_clients_share_outside_slot
#print axioms contractedParallel
#print axioms contracted_slots_eq_iff
end MatroidBounds
