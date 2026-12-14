import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Rat.Cast.Order

namespace LeanSuite.PPTSlot
open Filter Topology
noncomputable section

/-- The manuscript's reset uses rational fifth powers without
asserting that a general rational parameter has a rational root. -/
theorem rational_fifth_power_sequence (t : ℕ→ℚ)
    (ht : ∀ n, 0<t n) (hlim : Tendsto (fun n => (t n:ℝ)) atTop (𝓝 0)) :
    (∀ n, 0<(t n)^5) ∧
      Tendsto (fun n => (((t n)^5:ℚ):ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun n => (((t n)^5:ℚ):ℝ)) atTop (𝓝 0) := by
    push_cast
    simpa using hlim.pow 5
  exact ⟨fun n => pow_pos (ht n) _,h⟩

/-- Exact exponent arithmetic of the verified local compression:
the trace cost is independent of the restoration length k=5L. -/
theorem transition_fifth_power_bounds (t C D E x y z : ℝ) (L : ℕ)
    (htrace : x≤C/t^5) (hpair : y≤D*t^(5*L+4-4)) (hterm : z≤E*t^(5*L)) :
    let τ := t^5
    x≤C/τ ∧ y≤D*τ^L ∧ z≤E*τ^L := by
  dsimp only
  rw [← pow_mul]
  have e : 5*L+4-4=5*L := by omega
  exact ⟨htrace,e ▸ hpair,hterm⟩

#print axioms rational_fifth_power_sequence
#print axioms transition_fifth_power_bounds
end
end LeanSuite.PPTSlot
