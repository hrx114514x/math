import BHWitness.Rank
import BHWitness.Linear
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.BigOperators

namespace BHWitness
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def XR (e : I) : ℝ := (x e : ℝ)

def FeasibleReal (a : I → ℝ) : Prop :=
  (∀ e, 0 ≤ a e) ∧ ∀ v, (∑ e ∈ inc v, a e) ≤ 1

def BasicReal (a : I → ℝ) : Prop :=
  ∀ b c : I → ℝ, FeasibleReal b → FeasibleReal c →
    (∀ e, a e = (b e + c e) / 2) → b = a ∧ c = a

theorem XR_tight (v : I) : (∑ e ∈ inc v, XR e) = 1 := by
  unfold XR
  rw [← Rat.cast_sum, all_tight, Rat.cast_one]

theorem XR_pos (e : I) : 0 < XR e := by
  unfold XR
  exact Rat.cast_pos.mpr (x_pos e)

theorem XR_feasible : FeasibleReal XR :=
  ⟨fun e => (XR_pos e).le, fun v => (XR_tight v).le⟩

theorem XR_le_one (e : I) : XR e ≤ 1 := by
  have hpos : 0 < (pts e).card := by
    rw [edge_card]
    rcases w_values e.1 with h | h <;> omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp hpos
  have := Finset.single_le_sum (f := XR) (fun f _ => (XR_pos f).le) ((incidence_dual v e).mp hv)
  linarith [XR_tight v]

theorem only_tight_real (a : I → ℝ) (h : ∀ v, (∑ e ∈ inc v, a e) = 1) :
    a = XR := by
  apply lifted_injective ℝ
  funext v
  rw [mat_times, mat_times, h, XR_tight]

theorem XR_basic : BasicReal XR := by
  intro b c hb hc hbc
  have hS (v : I) : (∑ e ∈ inc v, b e) + (∑ e ∈ inc v, c e) = 2 := by
    have hv := XR_tight v
    simp_rw [hbc] at hv
    rw [← Finset.sum_div, Finset.sum_add_distrib] at hv
    linarith
  constructor <;> apply only_tight_real <;> intro v
  · linarith [hS v, hb.2 v, hc.2 v]
  · linarith [hS v, hb.2 v, hc.2 v]

noncomputable def discReal (n : ℕ) : ℝ := (n : ℝ) / ((n : ℝ)^2 - n + 1)
noncomputable def massReal (e : I) : ℝ := ∑ f ∈ closed e, discReal (pts f).card * XR f

theorem massReal_eq (e : I) : massReal e = (mass e : ℝ) := by
  simp only [massReal, mass, discount_is_actual_rank, XR, discReal, disc,
    Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_add,
    Rat.cast_pow, Rat.cast_natCast, Rat.cast_one]

theorem lower_cast : (lower : ℝ) = 1 + 22/65793 := by norm_num [lower]

theorem massReal_min : (∀ e, (1 : ℝ) + 22/65793 ≤ massReal e) ∧
    massReal (4,0) = (1 : ℝ) + 22/65793 := by
  constructor
  · intro e
    rw [massReal_eq, ← lower_cast]
    exact Rat.cast_le.mpr (mass_lower e)
  · rw [massReal_eq, min_at_type_four, lower_cast]

/-- The conclusion of Conjecture 2.4 is false even on this fixed
4470-vertex linear hypergraph with 4470 distinct edges. -/
theorem refute_local_rounding_conjecture :
    ¬ (∀ a : I → ℝ, FeasibleReal a → BasicReal a →
      (∃ e : I, (∑ f ∈ closed e, discReal (pts f).card * a f) ≤ 1)) := by
  intro h
  obtain ⟨e,he⟩ := h XR XR_feasible XR_basic
  change massReal e ≤ 1 at he
  have hmin := massReal_min.1 e
  linarith

#print axioms refute_local_rounding_conjecture
#print axioms massReal_min
#print axioms XR_le_one
#print axioms XR_basic

end BHWitness
