import Suite.FranklV22ThreeCopyFlagTests
import Mathlib.Analysis.SpecificLimits.Basic

namespace FranklV22ThreeCopyMaskFlag
open Finset Filter FranklV10MaskedThresholdProcess FranklV22ThreeCopyFlagTests
open scoped Topology

/-- Exact missed-detection mass for an independent Bernoulli mask and
an independent active test vector with a possibly different parameter. -/
theorem mask_miss (m : ℕ) (θ p : ℝ) :
    (∑ z : Fin m→Bool×Bool, if ∀ i,z i≠(true,true) then
      ∏ i,bernoulliMass θ (z i).1*bernoulliMass p (z i).2 else 0)=(1-θ*p)^m := by
  let w (z : Bool×Bool) := bernoulliMass θ z.1*bernoulliMass p z.2
  trans (∏ i : Fin m,∑ b : Bool×Bool,if b≠(true,true) then w b else 0)
  · convert product_event (I:=Fin m) (fun _ => w) (fun _ b => b≠(true,true)) using 1
    all_goals
      apply sum_congr rfl
      intro z _
      split_ifs <;> rfl
  have hsum : (∑ b : Bool×Bool,if b≠(true,true) then w b else 0)=1-θ*p := by
    rw [Fintype.sum_prod_type]
    simp [Fintype.sum_bool,w,bernoulliMass]
    ring
  simp only [hsum,prod_const,card_univ,Fintype.card_fin]

/-- All three explicit errors go to zero as the independent test count
goes to infinity. -/
theorem miss_limits {θ p : ℝ} (hθ : 0<θ) (hθ₁ : θ≤1) (hp : 0<p) (hp₁ : p≤1) :
    Tendsto (fun m : ℕ => (1-p)^m) atTop (𝓝 0) ∧
    Tendsto (fun m : ℕ => (1-p^2)^m) atTop (𝓝 0) ∧
    Tendsto (fun m : ℕ => (1-θ*p)^m) atTop (𝓝 0) := by
  have hint (r : ℝ) (hr : 0<r) (hr1 : r≤1) : Tendsto (fun m : ℕ => (1-r)^m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hr1) (by linarith)
  exact ⟨hint p hp hp₁,hint _ (pow_pos hp _) (by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hp₁)]),
    hint _ (mul_pos hθ hp) ((mul_le_mul_of_nonneg_right hθ₁ hp.le).trans (by simpa using hp₁))⟩

end FranklV22ThreeCopyMaskFlag
#print axioms FranklV22ThreeCopyMaskFlag.mask_miss
#print axioms FranklV22ThreeCopyMaskFlag.miss_limits
