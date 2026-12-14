import Mathlib.Tactic
import Mathlib.Data.Finset.Card

namespace PPTCover

/-- For L+R-1 product directions, a vector orthogonal to L of the left
or R of the right directions is zero if each corresponding subfamily spans.
This combinatorial conclusion applies to all complex test vectors, not merely real ones. -/
theorem two_sides {K X Y F : Type*} [Fintype K] [Zero X] [Zero Y]
    [MulZeroClass F] [NoZeroDivisors F] {L R : ℕ}
    (hcard : L + R ≤ Fintype.card K + 1)
    (left : K → X → F) (right : K → Y → F) (a : X) (b : Y)
    (hL : ∀ S : Finset K, L ≤ S.card → (∀ i ∈ S, left i a = 0) → a = 0)
    (hR : ∀ S : Finset K, R ≤ S.card → (∀ i ∈ S, right i b = 0) → b = 0)
    (hz : ∀ i, left i a * right i b = 0) :
    a = 0 ∨ b = 0 := by
  classical
  let S : Finset K := Finset.univ.filter (fun i => left i a = 0)
  let T : Finset K := Finset.univ \ S
  have hsum : T.card + S.card = Fintype.card K := by
    simpa [T] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  by_cases hLS : L ≤ S.card
  · left
    exact hL S hLS (by intro i hi; exact (Finset.mem_filter.mp hi).2)
  · right
    apply hR T (by omega)
    intro i hi
    have hn : left i a ≠ 0 := by
      intro h
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact (mul_eq_zero.mp (hz i)).resolve_left hn

#print axioms two_sides

end PPTCover
