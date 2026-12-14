import Suite.PrattResumeIteratesSeedEarlyCompact
import Suite.PrattResumeIteratesSeedEarlyLcm
import Suite.PrattResumeEulerLateLowerTypical

namespace Pratt
open Set Filter
open scoped Topology BigOperators Classical
noncomputable section

/-- The literal floor consumes at most the slack between the
two cutoffs, and the same scalar comparison works on φ and λ. -/
theorem pratt_early_log_lower_of_literal_lcm {a b ε T : ℝ} {m : ℕ}
    (hT : 0<T) (he : 0<ε) (ha : ε≤a) (hg : a-ε≤b-ε/4)
    (hGrow : (2:ℝ)≤Real.exp ((ε/4)*T)) (hm : 0<m)
    (hLcm : prattLcmUpTo ⌊Real.exp (b*T)⌋₊∣m) :
    (a-ε)*T≤Real.log (prattLcmReach m:ℝ) := by
  let A := Real.exp ((a-ε)*T)
  let B := Real.exp (b*T)
  have A1 : 1≤A := Real.one_le_exp (mul_nonneg (sub_nonneg.mpr ha) hT.le)
  have Ag : A*2≤A*Real.exp ((ε/4)*T) := mul_le_mul_of_nonneg_left hGrow (Real.exp_pos _).le
  have AB : A*Real.exp ((ε/4)*T)≤B := by
    dsimp [A,B]
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have H := mul_le_mul_of_nonneg_right hg hT.le
    nlinarith only [H]
  have L : A+1≤B := by linarith only [A1,Ag.trans AB]
  have floor : A≤(⌊B⌋₊:ℝ) := by linarith only [L,Nat.lt_floor_add_one B]
  have R := (pratt_lcm_reach_iff hm ⌊B⌋₊).mpr hLcm
  have form : A≤(prattLcmReach m:ℝ) := floor.trans (by exact_mod_cast R)
  exact (Real.le_log_iff_exp_le (by exact_mod_cast pratt_lcm_reach_pos hm)).mpr form

theorem pratt_early_trivial_log_lower {a ε T : ℝ} {m : ℕ}
    (hT : 0≤T) (ha : a≤ε) (hm : 0<m) :
    (a-ε)*T≤Real.log (prattLcmReach m:ℝ) := by
  exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) hT).trans
    (Real.log_nonneg (by exact_mod_cast pratt_lcm_reach_pos hm))

#print axioms pratt_early_log_lower_of_literal_lcm
end
end Pratt
