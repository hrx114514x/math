import Suite.MatroidPressureRank
import Mathlib.Algebra.BigOperators.Field
import Suite.MatroidBlockRanks
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace MatroidPressure
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem minor_row (i : Elem) :
    ∃ r : Row, rowSetMinor i = fullRow r := by
  obtain ⟨h₀, h⟩ := minor_source i
  have h' : minorId i < 774 := by rw [← size_data.1]; exact h₀
  exact ⟨⟨minorId i,h'⟩, by simp only [rowSetMinor, fullRow, h]⟩

noncomputable def xr (e : Elem) : ℝ := (demand e.val : ℝ)/126

def InRankPolytope (a : Elem → ℝ) : Prop :=
  (∀ e, 0 ≤ a e) ∧
  ∀ (r : Row) (s : Finset Elem), s ⊆ fullRow r → ∑ e ∈ s, a e ≤ localRank r s

theorem xr_positive (e : Elem) : 0 < xr e := by
  have h : 0 < demand e.val := by unfold demand; split_ifs <;> decide
  exact div_pos (by exact_mod_cast h) (by norm_num)

theorem xr_load (s : Finset Elem) :
    (∑ e ∈ s, xr e) = ((∑ e ∈ s, demand e.val : ℕ) : ℝ)/126 := by
  simp only [xr, ← Finset.sum_div, Nat.cast_sum]

theorem xr_tight (r : Row) :
    (∑ e ∈ fullRow r, xr e) = localRank r (fullRow r) := by
  rw [xr_load, integer_tight]
  norm_num [Nat.cast_mul]

theorem xr_in_polytope : InRankPolytope xr := by
  constructor
  · intro e
    exact (xr_positive e).le
  · intro r s hs
    rw [xr_load, div_le_iff₀ (by norm_num : (0 : ℝ) < 126)]
    have hi : ((∑ e ∈ s, demand e.val : ℕ) : ℝ) ≤ 126 * localRank r s := by
      exact_mod_cast integer_subrank r s hs
    linarith

theorem unique_with_tight_rows (a : Elem → ℝ)
    (h : ∀ r : Row, ∑ e ∈ fullRow r, a e = localRank r (fullRow r)) :
    a = xr := by
  apply minor_injective ℝ
  funext i
  obtain ⟨r, hr⟩ := minor_row i
  have hf (b : Elem → ℝ) : (minorMatrix ℝ).mulVec b i = ∑ e ∈ rowSetMinor i, b e := by
    simp [minorMatrix, Matrix.mulVec, dotProduct, ite_mul, ← Finset.sum_filter]
  rw [hf,hf,hr,h,xr_tight]

/-- Exact extremality for every strict convex combination in the concrete
    769-dimensional intersection of the block rank inequalities. -/
theorem xr_extreme_convex_combination (a b : Elem → ℝ) (ha : InRankPolytope a)
    (hb : InRankPolytope b) (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1)
    (hcombo : ∀ e, xr e = t * a e + (1-t) * b e) : a = xr ∧ b = xr := by
  have ht (r : Row) :
      t * (∑ e ∈ fullRow r, a e) + (1-t) * (∑ e ∈ fullRow r, b e) =
        localRank r (fullRow r) := by
    have h := xr_tight r
    simp_rw [hcombo] at h
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
    exact h
  have hpos : 0 < 1-t := by linarith
  constructor <;> apply unique_with_tight_rows <;> intro r
  · have ha' := ha.2 r (fullRow r) (Finset.Subset.refl _)
    have hb' := hb.2 r (fullRow r) (Finset.Subset.refl _)
    refine le_antisymm ha' (le_of_not_gt ?_)
    intro hl
    have hl' := mul_lt_mul_of_pos_left hl ht₀
    have hh := mul_le_mul_of_nonneg_left hb' hpos.le
    nlinarith only [ht r, hl', hh]
  · have ha' := ha.2 r (fullRow r) (Finset.Subset.refl _)
    have hb' := hb.2 r (fullRow r) (Finset.Subset.refl _)
    refine le_antisymm hb' (le_of_not_gt ?_)
    intro hl
    have hl' := mul_lt_mul_of_pos_left hl hpos
    have hh := mul_le_mul_of_nonneg_left ha' ht₀.le
    nlinarith only [ht r, hl', hh]

/-- Midpoint form of the exact 769-dimensional extremality theorem. -/
theorem xr_extreme (a b : Elem → ℝ) (ha : InRankPolytope a) (hb : InRankPolytope b)
    (hmid : ∀ e, xr e = (a e+b e)/2) : a = xr ∧ b = xr :=
  xr_extreme_convex_combination a b ha hb (1/2) (by norm_num) (by norm_num) fun e => by
    rw [hmid]
    ring

#print axioms xr_extreme_convex_combination
#print axioms xr_extreme
#print axioms integer_strict_slack
end MatroidPressure
