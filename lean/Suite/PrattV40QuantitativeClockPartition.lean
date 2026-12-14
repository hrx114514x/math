import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Suite.PrattV14ResidueIntervalCount

namespace QuantitativePratt
open scoped BigOperators

/-- In one residue clock the full windows are genuinely disjoint. -/
theorem congruent_clock_windows_disjoint (l a b : ℕ) (_hl : 0 < l)
    (hab : a ≠ b) (h : a ≡ b [MOD l]) :
    Disjoint (Finset.Ico a (a+l)) (Finset.Ico b (b+l)) := by
  have aux (u v : ℕ) (huv : u < v) (hh : u ≡ v [MOD l]) :
      Disjoint (Finset.Ico u (u+l)) (Finset.Ico v (v+l)) := by
    have hd := (Nat.modEq_iff_dvd' huv.le).mp hh
    have hle := Nat.le_of_dvd (show 0 < v-u by omega) hd
    rw [Finset.disjoint_left]
    intro x hx hy
    have hx' := Finset.mem_Ico.mp hx
    have hy' := Finset.mem_Ico.mp hy
    omega
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact aux a b hlt h
  · exact (aux b a hgt h.symm).symm

/-- Averaging over actual residue-clock fibers produces one clock with
at most the global fraction of failed windows. -/
theorem clock_with_fewer_failures {ι κ : Type*} [DecidableEq κ]
    (W F : Finset ι) (f : ι → κ) (hW : W.Nonempty) (hF : F ⊆ W)
    (theta : ℝ) (h : (F.card : ℝ) ≤ theta * W.card) :
    ∃ r ∈ W.image f, ((F.filter (fun i => f i = r)).card : ℝ) ≤
      theta * (W.filter (fun i => f i = r)).card := by
  classical
  by_contra! hx
  let U := W.image f
  have hFw : F.card = ∑ r ∈ U, (F.filter (fun i => f i = r)).card :=
    Finset.card_eq_sum_card_fiberwise (fun i hi => Finset.mem_image_of_mem f (hF hi))
  have hWw : W.card = ∑ r ∈ U, (W.filter (fun i => f i = r)).card :=
    Finset.card_eq_sum_card_fiberwise (fun i hi => Finset.mem_image_of_mem f hi)
  have hsum := Finset.sum_lt_sum_of_nonempty (hW.image f) hx
  have heF : (F.card : ℝ) = ∑ r ∈ U, ((F.filter (fun i => f i = r)).card : ℝ) := by exact_mod_cast hFw
  have heW : (W.card : ℝ) = ∑ r ∈ U, ((W.filter (fun i => f i = r)).card : ℝ) := by exact_mod_cast hWw
  rw [← Finset.mul_sum, ← heW, ← heF] at hsum
  exact (not_lt_of_ge h) hsum

/-- Counts of actual full windows on one residue clock differ by at most
one from the available length divided by the clock modulus. -/
theorem literal_clock_fiber_card_close (l N : ℕ) [NeZero l] (r : ZMod l) :
    |(((Finset.range N).filter (fun i : ℕ => (i : ZMod l) = r)).card : ℝ) -
        (N : ℝ) / l| ≤ 1 := by
  simpa only [zero_add, Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, mul_one] using
    Pratt.residue_set_interval_endpoint_bound l 0 N {r}

theorem literal_full_window_clock_lower (l h : ℕ) [NeZero l] (hlh : l ≤ h) (r : ZMod l) :
    (h : ℝ) / l - 2 ≤
      (((Finset.range (h-l+1)).filter (fun i : ℕ => (i : ZMod l) = r)).card : ℝ) := by
  have hpos : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have ha := (abs_le.mp (literal_clock_fiber_card_close l (h-l+1) r)).1
  push_cast [Nat.cast_sub hlh] at ha
  have hscale : (h : ℝ)/l - 2 ≤ ((h : ℝ)-l+1)/l - 1 := by
    rw [add_div, sub_div, div_self hpos.ne']
    linarith [show (0 : ℝ) ≤ 1 / l by positivity]
  exact hscale.trans (by linarith)

#print axioms literal_clock_fiber_card_close
#print axioms literal_full_window_clock_lower

#print axioms congruent_clock_windows_disjoint
#print axioms clock_with_fewer_failures
end QuantitativePratt
