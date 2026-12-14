import Suite.FranklV22ShiftEntropySeries
namespace FranklV22ShiftSeriesEndpoint
open Finset Filter FranklV22ShiftEntropySeries
open scoped Topology

theorem telescoping (N : ℕ) : (∑ n∈range (N+2),coef n) = 1 - ((N:ℝ)+1)⁻¹ := by
  induction N with
  | zero => norm_num [sum_range_succ,coef]
  | succ N ih =>
    rw [show N.succ+2=(N+2)+1 by omega,sum_range_succ,ih]
    simp only [coef,Nat.cast_succ]
    have h₁ : (N:ℝ)+1 ≠ 0 := by positivity
    have h₂ : (N:ℝ)+2 ≠ 0 := by positivity
    rw [show (N:ℝ)+1+1=(N:ℝ)+2 by ring]
    field_simp [h₁,h₂]
    <;> ring

theorem series_endpoint : Tendsto (fun N => ∑ n∈range N,coef n) atTop (𝓝 1) := by
  apply (tendsto_add_atTop_iff_nat 2).mp
  simp only [telescoping]
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_inv_atTop_zero.comp ht)

end FranklV22ShiftSeriesEndpoint
#print axioms FranklV22ShiftSeriesEndpoint.series_endpoint
