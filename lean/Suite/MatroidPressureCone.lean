import Mathlib.Data.Finset.BooleanAlgebra
import Suite.MatroidBlockRanks
import Suite.MatroidExtreme
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MatroidPressure
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def blockBasis (r : Row) : Finset (Finset Elem) :=
  (fullRow r).powerset.filter fun s =>
    localRank r s = s.card ∧ s.card = localRank r (fullRow r)

def centeredPressure (r : Row) (e : Elem) : ℤ :=
  (localPressure ⟨r.val % 129, Nat.mod_lt _ (by decide)⟩ e.val : ℤ) - 20

theorem basis_centered_nonpositive (r : Row) (s : Finset Elem) (hs : s ∈ blockBasis r) :
    (∑ e ∈ s, centeredPressure r e) ≤ 0 := by
  have h : ∀ r : Row, ((blockBasis r).filter fun s => 0 < ∑ e ∈ s, centeredPressure r e) = ∅ := by
    native_decide
  by_contra! hn
  have hh : s ∈ (blockBasis r).filter (fun s => 0 < ∑ e ∈ s, centeredPressure r e) :=
    Finset.mem_filter.mpr ⟨hs,hn⟩
  rw [h r] at hh
  exact Finset.not_mem_empty s hh

def incidencePressure (r : Row) (e : Elem) : ℤ :=
  if e ∈ fullRow r then centeredPressure r e else 0

theorem incidence_pressure_sum (e : Elem) :
    (∑ r : Row, incidencePressure r e) = (pressure e : ℤ) - 120 := by
  revert e
  native_decide

noncomputable def pReal (e : Elem) : ℝ := (pressure e : ℝ)/20

/-- On every block, the coordinate function is a nonnegative combination of
    incidence functions of actual bases of that block. -/
def InBasisCones (a : Elem → ℝ) : Prop :=
  ∀ r : Row, ∃ w : Finset Elem → ℝ,
    (∀ s ∈ blockBasis r, 0 ≤ w s) ∧
    ∀ e ∈ fullRow r, a e = ∑ s ∈ blockBasis r, if e ∈ s then w s else 0

theorem base_cone_budget (a : Elem → ℝ) (ha : InBasisCones a) :
    (∑ e : Elem, a e * (pReal e - 6)) ≤ 0 := by
  classical
  have hr (r : Row) :
      (∑ e ∈ fullRow r, a e * (centeredPressure r e : ℝ)) ≤ 0 := by
    obtain ⟨w,hw,haw⟩ := ha r
    calc
      _ = ∑ s ∈ blockBasis r, w s * (∑ e ∈ s, (centeredPressure r e : ℝ)) := by
        calc
          _ = ∑ e ∈ fullRow r, ∑ s ∈ blockBasis r,
              if e ∈ s then w s * (centeredPressure r e : ℝ) else 0 := by
            apply Finset.sum_congr rfl
            intro e he
            rw [haw e he, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro s _
            split <;> simp_all
          _ = _ := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro s hs
            have hsub : s ⊆ fullRow r :=
              Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
            have heq : (fullRow r).filter (fun e => e ∈ s) = s := by
              ext e
              simp only [Finset.mem_filter]
              exact ⟨And.right, fun he => ⟨hsub he,he⟩⟩
            rw [← Finset.sum_filter, heq, Finset.mul_sum]
      _ ≤ 0 := by
        apply Finset.sum_nonpos
        intro s hs
        have h₂ : (∑ e ∈ s, (centeredPressure r e : ℝ)) ≤ 0 := by
          exact_mod_cast basis_centered_nonpositive r s hs
        exact mul_nonpos_of_nonneg_of_nonpos (hw s hs) h₂
  have hrr (r : Row) :
      (∑ e : Elem, a e * (incidencePressure r e : ℝ)) ≤ 0 := by
    calc
      _ = ∑ e ∈ fullRow r, a e * (centeredPressure r e : ℝ) := by
        simp only [incidencePressure, apply_ite (Int.cast : ℤ → ℝ), Int.cast_zero,
          mul_ite, mul_zero, ← Finset.sum_filter, Finset.filter_univ_mem]
      _ ≤ _ := hr r
  have htot : (∑ r : Row, ∑ e : Elem, a e * (incidencePressure r e : ℝ)) ≤ 0 :=
    Finset.sum_nonpos (fun r _ => hrr r)
  rw [Finset.sum_comm] at htot
  have heq : (∑ e : Elem, ∑ r : Row, a e * (incidencePressure r e : ℝ)) =
      20 * (∑ e : Elem, a e * (pReal e - 6)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [← Finset.mul_sum, ← Int.cast_sum, incidence_pressure_sum, Int.cast_sub]
    simp only [Int.cast_natCast, Int.cast_ofNat, pReal]
    ring
  rw [heq] at htot
  linarith

/-- Genuine obstruction to the simultaneous real basis-cone test, with
    the aggregate local inequality proved directly from the certified rows. -/
theorem no_basis_cone_separator (a : Elem → ℝ) (hn : ∀ e, 0 ≤ a e)
    (hpos : ∃ e, 0 < a e) (hb : InBasisCones a)
    (hs : (∑ e : Elem, a e * (1-5*xr e)) ≤ 0) : False := by
  have hbase := base_cone_budget a hb
  have hlocal (e : Elem) : 0 < pReal e - 5*xr e - 5 := by
    have hCast : (demand e.val : ℝ)*250 + 501*63 + 182 ≤ (pressure e : ℝ)*315 := by
      exact_mod_cast pressure_margin e
    unfold pReal xr
    linarith only [hCast]
  let z : Elem → ℝ := fun e => a e * (pReal e - 5*xr e - 5)
  have hz : 0 < ∑ e : Elem, z e := by
    obtain ⟨e,he⟩ := hpos
    exact Finset.sum_pos' (fun f _ => mul_nonneg (hn f) (hlocal f).le)
      ⟨e,Finset.mem_univ e, mul_pos he (hlocal e)⟩
  have hsum :
      (∑ e : Elem, z e) =
      (∑ e : Elem, a e * (pReal e - 6)) + (∑ e : Elem, a e * (1-5*xr e)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    dsimp [z]
    ring
  linarith

#print axioms no_basis_cone_separator
end MatroidPressure
