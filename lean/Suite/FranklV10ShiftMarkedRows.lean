import Suite.FranklV10ShiftMarkerEntropy
import Suite.FranklV10ShiftMarkerProduct

namespace FranklV10ShiftMarkedRows
open Finset Function FranklV10ShiftMarkers FranklV10ShiftMarkerEntropy FranklV10ShiftMarkerProduct
open FranklV10MaskedJointChain FranklV10MaskedObserveInjective
noncomputable section
variable {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

def markRows (m : I→Bool×Bool) (x : R→I→Bool) : R→I→Bool×Bool :=
  fun r i => markBit (x r i) (m i)

def duplicateRows (x : R→I→Bool) : R→I→Bool×Bool :=
  fun r i => (x r i,x r i)

theorem duplicateRows_injective : Injective (duplicateRows (I := I) (R := R)) := by
  intro x y hh
  funext r i
  exact congrArg (fun q : R→I→Bool×Bool => (q r i).1) hh

theorem markRows_good_injective (m : I→Bool×Bool) (hm : m∈goodMarkers) :
    Injective (markRows (R := R) m) := by
  intro x y hh
  funext r i
  have hmi := (mem_filter.mp hm).2 i
  have he := congrArg (fun q : R→I→Bool×Bool => ((q r i).1 && (q r i).2)) hh
  change ((markBit (x r i) (m i)).1 && (markBit (x r i) (m i)).2)=
    ((markBit (y r i) (m i)).1 && (markBit (y r i) (m i)).2) at he
  rwa [marker_exact_recovery _ _ hmi,marker_exact_recovery _ _ hmi] at he

/-- The genuine finite marker regularization preserves at least
(1−#sites·δ) of the input entropy, regardless of dependence
between its rows or coordinates. -/
theorem marked_rows_retain_entropy (S : Finset (R→I→Bool)) (p : (R→I→Bool)→ℝ) (b : I→ℝ) (δ : ℝ)
    (hp : ∀ x∈S,0≤p x) (hP : ∑ x∈S,p x=1)
    (hδ₀ : 0≤δ) (hδ : ∀ i,2*δ≤b i) (hb : ∀ i,2*b i≤1) :
    (1-(Fintype.card I:ℝ)*δ)*obsEntropy S p id≤
      obsEntropy (univ×ˢS) (fun w => markerLaw b δ w.1*p w.2) (fun w => markRows w.1 w.2) := by
  have hq (m : I→Bool×Bool) : 0≤markerLaw b δ m :=
    (pow_nonneg hδ₀ _).trans (marker_law_lower b δ m hδ₀ hδ hb)
  have h := marker_recovery_entropy (S := S) (L := Finset.univ) (p := p) (q := markerLaw b δ)
    (f := markRows) (g := duplicateRows) duplicateRows_injective goodMarkers (subset_univ _)
    markRows_good_injective hp hP (fun m _ => hq m) (marker_law_normalized b δ)
  have hrep := observation_entropy_injective S p id duplicateRows duplicateRows_injective
  change obsEntropy S p duplicateRows=obsEntropy S p id at hrep
  rw [hrep] at h
  exact (mul_le_mul_of_nonneg_right (marker_good_mass_lower b δ hδ₀ hδ hb)
    (observed_entropy_nonnegative S p id hp hP)).trans h

theorem marked_rows_preserve_or (m l : I→Bool×Bool) (x y : R→I→Bool) :
    markRows (fun i => ((m i).1 || (l i).1,(m i).2 || (l i).2))
      (fun r i => x r i || y r i) =
      fun r i => (((markRows m x r i).1 || (markRows l y r i).1),
        ((markRows m x r i).2 || (markRows l y r i).2)) := by
  funext r i
  exact marker_or_union (x r i) (y r i) (m i) (l i)

end
end FranklV10ShiftMarkedRows
#print axioms FranklV10ShiftMarkedRows.marked_rows_retain_entropy
#print axioms FranklV10ShiftMarkedRows.marked_rows_preserve_or
