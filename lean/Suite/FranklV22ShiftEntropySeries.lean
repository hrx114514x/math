import Suite.FranklV10ShiftTwoAtom
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
namespace FranklV22ShiftEntropySeries
open Finset Filter
open scoped Topology

theorem binary_series {z : ℝ} (hz : 0≤z) (hz1 : z<1) :
    HasSum (fun n : ℕ => z^(n+2) / ((n+1:ℝ)*(n+2)))
      (z + (1-z)*Real.log (1-z)) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (show |z| < 1 by simpa [abs_of_nonneg hz])
  have h₁ : HasSum (fun n : ℕ => z^(n+2)/(n+2:ℝ)) (-Real.log (1-z)-z) := by
    have hh := (hasSum_nat_add_iff' 1).mpr h
    norm_num [sum_range_one, Nat.cast_add, add_assoc] at hh ⊢; exact hh
  have h₂ := (h.mul_left z).sub h₁
  convert h₂ using 1
  · ext n
    have hnp : (0:ℝ)<(n:ℝ)+1 := by positivity
    have hnpp : (0:ℝ)<(n:ℝ)+2 := by positivity
    rw [show z^(n+2)=z*z^(n+1) by rw [pow_succ']]
    field_simp [ne_of_gt hnp, ne_of_gt hnpp]
    ring
  · ring

noncomputable def coef : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | n+2 => 1 / ((n+1:ℝ)*(n+2))

theorem coef_nonneg (n : ℕ) : 0 ≤ coef n := by
  rcases n with _ | (_ | n)
  · simp [coef]
  · simp [coef]
  · simp only [coef]
    positivity

theorem padded_series {z : ℝ} (hz : 0≤z) (hz1 : z<1) :
    HasSum (fun n : ℕ => coef n*z^n) (z + (1-z)*Real.log (1-z)) := by
  apply (hasSum_nat_add_iff' 2).mp
  have hsum : ∑ i ∈ range 2, coef i*z^i = 0 := by
    norm_num [sum_range_succ,coef]
  rw [hsum,sub_zero]
  convert binary_series hz hz1 using 1
  ext n
  simp [coef, div_eq_mul_inv, mul_comm]

end FranklV22ShiftEntropySeries
#print axioms FranklV22ShiftEntropySeries.binary_series
