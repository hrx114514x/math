import Suite.PrattTruncation

namespace Pratt
set_option maxHeartbeats 650000

/-- A full labelled route, recording predecessor labels from terminal
    backwards. Unlike an abstract reachability proposition, the witness
    has an actual ordered trace available to the frontier construction. -/
inductive LabelledRoute {α : Type*} (R : α → α → Prop) (root : α) : α → List α → Prop where
  | empty : LabelledRoute R root root []
  | grow {p q : α} {ls : List α} : LabelledRoute R root p ls  →  R p q  → 
      LabelledRoute R root q (p::ls)

theorem route_rank_le {α : Type*} {R : α → α → Prop} {a b : α} {ls : List α}
    (rank : α → ℕ) (hR : ∀ p q,R p q → rank p < rank q) (h : LabelledRoute R a b ls) :
    rank a ≤ rank b := by
  induction h with
  | empty => exact le_rfl
  | @grow p q l H Hpq ih => exact ih.trans (hR p q Hpq).le

theorem route_rank_lt_of_nonempty {α : Type*} {R : α → α → Prop} {a b : α} {ls : List α}
    (rank : α → ℕ) (hR : ∀ p q,R p q → rank p < rank q) (h : LabelledRoute R a b ls) :
    ls≠[]  →  rank a < rank b := by
  intro hn
  cases h with
  | empty => exact (hn rfl).elim
  | @grow p q l H Hpq =>
      exact (route_rank_le rank hR H).trans_lt (hR _ _ Hpq)

/-- A strictly increasing relation with unique predecessor gives an
    actual unique rooted route, even if its length was not fixed. -/
theorem labelledRoute_unique {α : Type*} {R : α → α → Prop}
    (rank : α → ℕ) (hR : ∀ p q,R p q → rank p < rank q)
    (hU : ∀ p r q,R p q → R r q → p=r)
    {a b : α} {L M : List α}
    (hL : LabelledRoute R a b L) (hM : LabelledRoute R a b M) : L=M := by
  induction hL generalizing M with
  | empty =>
      by_cases H : M=[]
      · exact H.symm
      · exact (lt_irrefl _ (route_rank_lt_of_nonempty rank hR hM H)).elim
  | @grow p q ls hpre hedge ih =>
      cases hM with
      | empty =>
          exfalso
          exact (lt_irrefl _ (route_rank_lt_of_nonempty rank hR
            (LabelledRoute.grow hpre hedge) (by simp)))
      | @grow r _ ms hpre' hedge' =>
          have heq := hU p r q hedge hedge'
          subst r
          exact congrArg (fun t=>p::t) (ih hpre')

def lowWindowPrimeLink (Q p q : ℕ) : Prop :=
  Q<p ∧ q≤Q*Q ∧ p∈children q

/-- The actual prime routes in the quadratic window cannot re-merge.
    This is stronger than a local degree count: it identifies the whole
    trace to each terminal, and entails unique frontier ancestry. -/
theorem lowWindow_prime_route_unique {Q a b : ℕ} {L M : List ℕ}
    (hL : LabelledRoute (lowWindowPrimeLink Q) a b L)
    (hM : LabelledRoute (lowWindowPrimeLink Q) a b M) : L=M :=
  labelledRoute_unique id (fun _ _ h=>child_lt h.2.2)
    (fun _ _ _ h h' => child_unique_above_sqrt h.2.1 h.2.2 h'.2.2 h.1 h'.1) hL hM

def firstRouteFrontier (P : ℕ → Bool) (b : ℕ) (L : List ℕ) : Option ℕ :=
  (L.reverse ++ [b]).find? P

theorem lowWindow_prime_frontier_unique {Q a b : ℕ} {L M : List ℕ} (P : ℕ → Bool)
    (hL : LabelledRoute (lowWindowPrimeLink Q) a b L)
    (hM : LabelledRoute (lowWindowPrimeLink Q) a b M) :
    firstRouteFrontier P b L=firstRouteFrontier P b M :=
  congrArg (firstRouteFrontier P b) (lowWindow_prime_route_unique hL hM)

#print axioms labelledRoute_unique
#print axioms lowWindow_prime_frontier_unique
end Pratt
