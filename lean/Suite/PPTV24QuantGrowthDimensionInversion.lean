import Suite.PPTV24QuantSourceGrowthDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace LeanSuite.PPTSlot
open Filter
open scoped Topology
noncomputable section

theorem quant_growth_tower_loglog_le (m : ℕ) :
    Real.log (Real.log ((2^(2^(9*m+11):ℕ):ℕ):ℝ))≤(9*(m:ℝ)+11) := by
  have l2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have l2' : Real.log 2≤1 := Real.log_le_sub_one_of_pos (by norm_num) |>.trans (by norm_num)
  push_cast
  rw [Real.log_pow,Real.log_mul (by positivity) l2.ne']
  push_cast
  rw [Real.log_pow]
  push_cast
  have A := mul_le_mul_of_nonneg_left l2' (by positivity : 0≤9*(m:ℝ)+11)
  have Z := Real.log_nonpos l2.le l2'
  linarith only [A,Z]

/-- Explicit inverse of the checked dimension budget. For every
sufficiently large integer dimension the stage can run at least
(log log d)/36 links, provided the operator recurrence is realized. -/
theorem quant_growth_tower_fit_all_large_dimensions :
    ∀ᶠ d : ℕ in atTop, ∃ m : ℕ, 0<m ∧
      2^(2^(9*m+11):ℕ)≤d ∧ Real.log (Real.log (d:ℝ))/36≤(m:ℝ) := by
  have D := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun d : ℕ=>(d:ℝ)) atTop atTop))
  filter_upwards [eventually_ge_atTop (2:ℕ),D.eventually_ge_atTop (126:ℝ)] with d d2 h
  let L := Real.log (Real.log (d:ℝ))
  change 126≤L at h
  let m := ⌊L/18-2⌋₊
  have R0 : 0≤L/18-2 := by linarith
  have M1 : (m:ℝ)≤L/18-2 := Nat.floor_le R0
  have M2 : L/18-2<(m:ℝ)+1 := Nat.lt_floor_add_one _
  have ml : L/36≤(m:ℝ) := by linarith only [h,M2]
  have m0 : 0<m := by exact_mod_cast (show 0<(m:ℝ) by linarith only [h,ml])
  refine ⟨m,m0,?_,ml⟩
  let q : ℕ := 2^(2^(9*m+11):ℕ)
  have q1 : (1:ℝ)<q := by
    exact_mod_cast (show 1<q by
      dsimp [q]; exact one_lt_pow₀ (by decide) (by positivity))
  have d1 : (1:ℝ)<d := by exact_mod_cast (show 1<d by omega)
  have Log : Real.log (Real.log (q:ℝ))≤L :=
    (quant_growth_tower_loglog_le m).trans (by linarith only [h,M1])
  have HL := (Real.log_le_log_iff (Real.log_pos q1) (Real.log_pos d1)).mp Log
  have LD := (Real.log_le_log_iff (by linarith only [q1]) (by linarith only [d1])).mp HL
  exact_mod_cast LD

#print axioms quant_growth_tower_fit_all_large_dimensions
end
end LeanSuite.PPTSlot
