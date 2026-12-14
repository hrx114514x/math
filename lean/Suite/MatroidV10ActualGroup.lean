import Suite.MatroidV10Slots

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E C : Type} [DecidableEq E]

/-- A valid singly blocked client carries exactly its blocking color and
    pivot plus all remaining contracted nonloop tests. -/
structure SimpleClient (r : C → Finset E → ℕ) (S : Finset E) (f : E) where
  item : E
  blocker : C
  outside : item ∉ S
  parallel : r blocker {f} = 1 ∧ r blocker {item} = 1 ∧ r blocker {f,item} ≤ 1
  free : ∀ c, c ≠ blocker → r c (insert item S) = r c S + 1

def choosePivotLabel
    (r : C → Finset E → ℕ) (S : Finset E)
    (hm : ∀ c, ∀ ⦃A B⦄, A ⊆ B → r c A ≤ r c B)
    (hs : ∀ c A B, r c (A ∪ B) + r c (A ∩ B) ≤ r c A + r c B)
    (f : E) (u : Option (SimpleClient r S f)) (c : C) :
      Sum E (Quotient (contractedParallel (r c) S (hm c) (hs c))) := by
  classical
  exact match u with
  | none => Sum.inl f
  | some v => if h : c = v.blocker then Sum.inl f
    else Sum.inr (Quotient.mk _ ⟨v.item,v.free c h⟩)

/-- Complete original pairwise intersection in a pivot group, with
    actual center colors and real parallel quotient labels constructed. -/
theorem actual_group_clients_intersect [Nonempty C]
    (r : C → Finset E → ℕ) (q : E → ℝ)
    (hm : ∀ c, ∀ ⦃A B⦄, A ⊆ B → r c A ≤ r c B)
    (hs : ∀ c A B, r c (A ∪ B) + r c (A ∩ B) ≤ r c A + r c B)
    (hcard : ∀ c X, r c X ≤ X.card)
    (hstep : ∀ c X e, r c (insert e X) ≤ r c X + 1)
    (S : Finset E) (f : E) (hf : f ∈ S) (hpos : 0 < q f)
    (hS : ∀ c, r c S = S.card)
    (hopt : ∀ T : Finset E, (∀ c, r c T = T.card) → rankLoad q T ≤ rankLoad q S)
    (u v : Option (SimpleClient r S f))
    (hu : ∀ a, u = some a → q a.item = q f)
    (hv : ∀ a, v = some a → q a.item = q f)
    (hd : ∀ a b, u = some a → v = some b → a = b ∨ a.item ≠ b.item) :
    ∃ c, choosePivotLabel r S hm hs f u c = choosePivotLabel r S hm hs f v c := by
  classical
  cases u with
  | none =>
    cases v with
    | none => exact ⟨Classical.choice inferInstance,rfl⟩
    | some b => exact ⟨b.blocker,by simp [choosePivotLabel]⟩
  | some a =>
    cases v with
    | none => exact ⟨a.blocker,by simp [choosePivotLabel]⟩
    | some b =>
      by_cases h : a.blocker = b.blocker
      · exact ⟨a.blocker,by simp [choosePivotLabel,h]⟩
      have hab : a.item ≠ b.item := (hd a b rfl rfl).resolve_left (fun hh => h (congrArg SimpleClient.blocker hh))
      have hprice : q f < q a.item + q b.item := by rw [hu a rfl,hv b rfl]; linarith
      obtain ⟨c,hca,hcb,hq⟩ := distinct_blocker_clients_share_outside_slot
        r q hm hs hcard hstep S f a.item b.item a.blocker b.blocker h
        hf a.outside b.outside hab hS a.parallel b.parallel a.free b.free hprice hopt
      exact ⟨c,by simpa [choosePivotLabel,hca,hcb] using congrArg (Sum.inr (α := E)) hq⟩

#print axioms choosePivotLabel
#print axioms actual_group_clients_intersect
end
end MatroidBounds
