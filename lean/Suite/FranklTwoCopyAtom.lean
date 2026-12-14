import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

namespace FranklTwoCopyAtom

/-- On a single point the two-element output arises iff all draws avoid the
occupied singleton and at least one is the two-element family. The two terms
are the corresponding independent probabilities under the calibration law. -/
def active (j : ℕ) : ℚ := (3/4)^j - (1/4)^j

theorem active_one : active 1 = 1/2 := by norm_num [active]

theorem active_two : active 2 = 1/2 := by norm_num [active]

theorem active_three : active 3 = 13/32 := by norm_num [active]

theorem active_step {j : ℕ} (hj : 1 ≤ j) : active (j+1) ≤ active j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  have h : (1/4:ℚ)^k ≤ (3/4)^k := by gcongr <;> norm_num
  unfold active
  simp only [pow_add, pow_one]
  nlinarith

/-- Uniform gap for all arities at least three, used in companion/two-copies.md. -/
theorem active_uniform_gap {j : ℕ} (hj : 3 ≤ j) :
    3/32 ≤ active 1 - active j := by
  have hh : active j ≤ active 3 := by
    induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact (active_step (by omega)).trans ih
  rw [active_three] at hh
  rw [active_one]
  linarith

end FranklTwoCopyAtom

#print axioms FranklTwoCopyAtom.active_uniform_gap
