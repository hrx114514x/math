import Mathlib.Data.Sym.Card
import Mathlib.Data.Finset.Powerset

namespace LeanSuite.PPTSlot

/-- A shortest main path has n ordered hops. The chosen positions mark the k
excursion tokens interleaved with those hops; excursions are ordered by their
positions. The multiset records the number of internal clock steps spent in
each of the k excursions. Its multiplicities are the residence step counts. -/
abbrev uniformExcursionSchedule (n k s : ℕ) :=
    ((Finset.univ : Finset (Fin (n+k))).powersetCard k) × Sym (Fin k) s

theorem uniform_excursion_schedule_count (n k s : ℕ) :
    Fintype.card (uniformExcursionSchedule n k s)=
      (n+k).choose k * Nat.multichoose k s := by
  simp [uniformExcursionSchedule,Fintype.card_prod,Finset.card_powersetCard,Sym.card_sym_eq_multichoose]

#print axioms uniform_excursion_schedule_count
end LeanSuite.PPTSlot
