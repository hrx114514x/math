import Suite.MatroidPressureLaw
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace MatroidPressure
open scoped BigOperators
set_option maxRecDepth 10000

/-- Cartesian product of the checked block laws *within* a single matroid.
    These laws are deliberately not coupled across the six matroids. -/
def bundleRow (i : Color) (j : Block) : Row := ⟨129 * i.val + j.val, by
  have hi := i.isLt
  have hj := j.isLt
  omega⟩

def BundleDomain (i : Color) : Finset (Block → Finset Elem) :=
  Fintype.piFinset fun j => (fullRow (bundleRow i j)).powerset

def BundleLaw (i : Color) (outcome : Block → Finset Elem) : ℚ :=
  ∏ j : Block, localPM (bundleRow i j) (outcome j)

theorem bundle_probability (i : Color) :
    (∀ t, 0 ≤ BundleLaw i t) ∧ (∑ t ∈ BundleDomain i, BundleLaw i t) = 1 := by
  classical
  constructor
  · intro t
    apply Finset.prod_nonneg
    intro j _
    exact (local_law (bundleRow i j)).1 _
  · unfold BundleLaw BundleDomain
    rw [← Finset.prod_univ_sum]
    simp only [(local_law _).2.1, Finset.prod_const_one]

theorem bundle_support (i : Color) (t : Block → Finset Elem) (ht : t ∈ BundleDomain i)
    (htpos : 0 < BundleLaw i t) (j : Block) :
    t j ⊆ fullRow (bundleRow i j) ∧ localRank (bundleRow i j) (t j) = (t j).card := by
  classical
  simp only [BundleDomain, Fintype.mem_piFinset] at ht
  have hsub := Finset.mem_powerset.mp (ht j)
  have hpos : 0 < localPM (bundleRow i j) (t j) := by
    have hnon := (local_law (bundleRow i j)).1 (t j)
    by_contra! hnot
    have hz : localPM (bundleRow i j) (t j) = 0 := le_antisymm hnot hnon
    have hprod : BundleLaw i t = 0 := Finset.prod_eq_zero (Finset.mem_univ j) hz
    rw [hprod] at htpos
    exact lt_irrefl _ htpos
  exact ⟨hsub, (local_law (bundleRow i j)).2.2.1 _ hsub hpos⟩

/-- A block event has exactly its prescribed probability in the product law. -/
theorem bundle_event (i : Color) (j : Block) (P : Finset Elem → Prop) [DecidablePred P] :
    (∑ t ∈ (BundleDomain i).filter (fun t => P (t j)), BundleLaw i t) =
    (∑ t ∈ (fullRow (bundleRow i j)).powerset.filter P, localPM (bundleRow i j) t) := by
  classical
  let dom (h : Block) := (fullRow (bundleRow i h)).powerset
  let dom' (h : Block) := if h = j then (dom h).filter P else dom h
  have hset : (BundleDomain i).filter (fun t => P (t j)) = Fintype.piFinset dom' := by
    ext t
    simp only [BundleDomain, Finset.mem_filter, Fintype.mem_piFinset]
    change (∀ h, t h ∈ dom h) ∧ P (t j) ↔ ∀ h, t h ∈ dom' h
    constructor
    · rintro ⟨h₁,h₂⟩ h
      by_cases he : h = j
      · subst h
        exact by simpa [dom'] using (Finset.mem_filter.mpr ⟨h₁ j, h₂⟩ : t j ∈ (dom j).filter P)
      · simpa [dom',he] using h₁ h
    · intro hh
      have hj : t j ∈ (dom j).filter P := by simpa [dom'] using hh j
      have hp := Finset.mem_filter.mp hj
      exact ⟨fun h => by
        by_cases he : h = j
        · subst h
          exact hp.1
        · simpa [dom',he] using hh h, hp.2⟩
  rw [hset]
  unfold BundleLaw
  rw [← Finset.prod_univ_sum, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have hrem : (∏ h ∈ (Finset.univ : Finset Block).erase j,
      ∑ s ∈ dom' h, localPM (bundleRow i h) s) = 1 := by
    apply Finset.prod_eq_one
    intro h hh
    have hne := (Finset.mem_erase.mp hh).1
    simpa only [dom', if_neg hne, dom] using (local_law (bundleRow i h)).2.1
  rw [hrem, mul_one]
  simp [dom', dom]

#print axioms bundle_event
#print axioms bundle_support
end MatroidPressure
