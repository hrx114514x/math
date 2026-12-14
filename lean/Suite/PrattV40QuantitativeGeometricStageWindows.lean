import Suite.PrattV40QuantitativeMultiClock
import Suite.PrattV40QuantitativeGeometricTailAbsorb
import Mathlib.Data.Complex.Exponential

namespace QuantitativePratt
open scoped BigOperators
noncomputable section

def nextPrattStageBase (A : ℝ) : ℕ := ⌈Real.exp (Real.exp (10*A))⌉₊

theorem nextPrattStage_log_lower (A : ℝ) :
    Real.exp (10*A) ≤ Real.log (nextPrattStageBase A) := by
  have hn : Real.exp (Real.exp (10*A)) ≤ (nextPrattStageBase A : ℝ) := Nat.le_ceil _
  have hh := Real.log_le_log (Real.exp_pos _) hn
  rwa [Real.log_exp] at hh

theorem nextPrattStage_previous_cap_small (A v : ℝ) (hA : 1 ≤ A)
    (hv : Real.exp (10*A) ≤ v) : 50*A ≤ v := by
  have H := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 10*A by linarith)
  have hA2 : A ≤ A^2 := by nlinarith
  nlinarith only [H,hA2,hv]

/-- Uniform upper window budgets used in the deterministic implication
from cheap new truncated cost to most local multiscale tests passing. -/
theorem actual_next_stage_upper_window_budgets (A v scale mu eta : ℝ)
    (hA : 1 ≤ A) (hv : Real.exp (10*A) ≤ v) (hsc : v ≤ scale)
    (hm : 1/2 ≤ mu) (hη : 0 ≤ eta) (hη1 : eta ≤ 1) :
    let N := ⌈4*scale/mu⌉₊
    let s := ⌈10*v/mu⌉₊
    let J := ⌊v/mu⌋₊
    A*N+eta*scale/2 ≤ scale^2 ∧ A*(s+J)+eta*v/2 ≤ v^2 := by
  intro N s J
  have hAv := nextPrattStage_previous_cap_small A v hA hv
  have hV : 1 ≤ v := by linarith
  have hS : 1 ≤ scale := hV.trans hsc
  have hm' : 0 < mu := by linarith
  have hN : (N:ℝ) ≤ 8*scale+1 :=
    (source_multi_prefix_window_length scale mu hm (by linarith)).2
  have hsj : (s:ℝ)+(J:ℝ) ≤ 22*v+1 := by
    have hSl : (s:ℝ) ≤ 10*v/mu+1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hJl : (J:ℝ) ≤ v/mu := Nat.floor_le (by positivity)
    have hS' : 10*v/mu ≤ 20*v := (div_le_iff₀ hm').mpr (by nlinarith)
    have hJ' : v/mu ≤ 2*v := (div_le_iff₀ hm').mpr (by nlinarith)
    linarith
  have h1 : A*(8*scale+1) ≤ (scale/50)*(8*scale+1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h2 : A*(22*v+1) ≤ (v/50)*(22*v+1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hx : eta*scale ≤ scale := by simpa using mul_le_mul_of_nonneg_right hη1 (by linarith : 0 ≤ scale)
  have hy : eta*v ≤ v := by simpa using mul_le_mul_of_nonneg_right hη1 (by linarith : 0 ≤ v)
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hN (show 0≤A by linarith),
      mul_le_mul_of_nonneg_right hS (show 0≤scale by linarith)]
  · push_cast
    nlinarith [mul_le_mul_of_nonneg_left hsj (show 0≤A by linarith),
      mul_le_mul_of_nonneg_right hV (show 0≤v by linarith)]

#print axioms nextPrattStage_log_lower
#print axioms nextPrattStage_previous_cap_small
#print axioms actual_next_stage_upper_window_budgets
end
end QuantitativePratt

