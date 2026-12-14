import Suite.MatroidPressure
import Mathlib.Data.Finset.Powerset

namespace MatroidPressure
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 10000

abbrev Row := Fin 774

def fullRow (r : Row) : Finset Elem :=
  ((rows[r.val]?.getD []).map (Fin.ofNat' 769)).toFinset

/-- Local direct-summand rank: rank one except for the first three blocks in
    each color. In those blocks, high elements form one parallel class and
    all other elements are in separate classes, at most rank two. -/
def localRank (r : Row) (s : Finset Elem) : ℕ :=
  if s.card = 0 then 0
  else if r.val % 129 < 3 ∧ 2 ≤ s.card ∧
       (s.filter fun e : Elem => 72 ≤ e.val).Nonempty then 2 else 1

theorem integer_tight (r : Row) :
    (∑ e ∈ fullRow r, demand e.val) = 126 * localRank r (fullRow r) := by
  exact (show ∀ r : Row,
    (∑ e ∈ fullRow r, demand e.val) = 126 * localRank r (fullRow r)
    from by native_decide) r

def badSubsets (r : Row) : Finset (Finset Elem) :=
  (fullRow r).powerset.filter fun s =>
    (∑ e ∈ s, demand e.val) > 126*localRank r s ∨
    (s.Nonempty ∧ s ≠ fullRow r ∧
      (∑ e ∈ s, demand e.val) = 126*localRank r s)

theorem badSubsets_empty (r : Row) : badSubsets r = ∅ :=
  (show ∀ r : Row, badSubsets r = ∅ from by native_decide) r

theorem integer_subrank (r : Row) (s : Finset Elem) (hs : s ⊆ fullRow r) :
    (∑ e ∈ s, demand e.val) ≤ 126*localRank r s := by
  by_contra hh
  have h : s ∈ badSubsets r :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs, Or.inl (lt_of_not_ge hh)⟩
  rw [badSubsets_empty] at h
  simpa using h

theorem integer_strict_slack (r : Row) (s : Finset Elem) (hs : s ⊆ fullRow r)
    (hpos : s.Nonempty) (hne : s ≠ fullRow r) :
    (∑ e ∈ s, demand e.val) < 126*localRank r s := by
  have hle := integer_subrank r s hs
  by_contra hh
  have heq := le_antisymm hle (le_of_not_gt hh)
  have h : s ∈ badSubsets r :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs, Or.inr ⟨hpos,hne,heq⟩⟩
  rw [badSubsets_empty] at h
  simpa using h


#print axioms integer_strict_slack
end MatroidPressure
