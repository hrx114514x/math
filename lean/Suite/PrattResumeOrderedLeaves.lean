import Suite.PrattResumePostFrontier
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.EquivFin

namespace Pratt

/-- A genuine word of k distinct endpoints in a given finite leaf set. -/
structure LeafOrder (L : Finset ℕ) (k : ℕ) where
  leaf : Fin k → {p // p∈L}
  distinct : Function.Injective leaf

theorem pratt_leaf_order_count (L : Finset ℕ) (k : ℕ) (hL : L.card=k) :
    Nat.card (LeafOrder L k)≤k.factorial := by
  classical
  let e := Finset.equivFinOfCardEq hL
  let F (x : LeafOrder L k) : Equiv.Perm (Fin k) :=
    Equiv.ofBijective (e ∘ x.leaf)
      ⟨e.injective.comp x.distinct,Finite.surjective_of_injective (e.injective.comp x.distinct)⟩
  have hi : Function.Injective F := by
    intro a b H
    cases a with
    | mk af ha =>
      cases b with
      | mk bf hb =>
        have E : af=bf := by
          funext i
          apply e.injective
          exact congrArg (fun g : Equiv.Perm (Fin k)=>g i) H
        subst bf
        rfl
  have G := Nat.card_le_card_of_injective F hi
  rw [show Nat.card (Equiv.Perm (Fin k))=k.factorial by rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]] at G
  exact G

theorem pratt_actual_route_tuples_unique_for_leaf_order
    (Q root k : ℕ) (e : Fin k→ℕ) (A B : Fin k→List ℕ)
    (hA : ∀ i,LabelledRoute (lowWindowPrimeLink Q) root (e i) (A i))
    (hB : ∀ i,LabelledRoute (lowWindowPrimeLink Q) root (e i) (B i)) : A=B := by
  funext i
  exact lowWindow_prime_route_unique (hA i) (hB i)

#print axioms pratt_leaf_order_count
#print axioms pratt_actual_route_tuples_unique_for_leaf_order
end Pratt
