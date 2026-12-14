import Suite.PrattResumeIteratesLcmBridge
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Pratt
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1350000

def prattEarlyEulerProfile (u : ℝ) : ℝ :=
  if u=0 then 0 else u*(1-Real.log u)

theorem pratt_early_profile_floor_peak :
    Tendsto (fun T : ℝ=>prattEarlyEulerProfile ((⌊T⌋₊:ℝ)/T)) atTop (𝓝 1) := by
  have hfloor : Tendsto (fun T : ℝ=>(⌊T⌋₊:ℝ)/T) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop
  have hprod : ContinuousAt (fun u : ℝ=>u*(1-Real.log u)) 1 :=
    continuousAt_id.mul (continuousAt_const.sub (Real.continuousAt_log (by norm_num)))
  have H : Tendsto (fun T : ℝ=>((⌊T⌋₊:ℝ)/T)*(1-Real.log ((⌊T⌋₊:ℝ)/T))) atTop (𝓝 1) := by
    simpa using hprod.tendsto.comp hfloor
  show Tendsto _ _ _
  convert H using 1
  ext T
  unfold prattEarlyEulerProfile
  split_ifs with h
  · rw [h,zero_mul]
  · rfl

/-- Conditional bridge used by the source EGPS consequence: the one-time
actual log-reach estimate at k=floor T alone implies simultaneous
divisibility by the whole small lcm on the same good samples. -/
theorem pratt_egps_from_one_time_profile (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ T : ℝ in atTop, ∀ m : ℕ, 0<m →
      |Real.log (prattLcmReach m:ℝ)/T-prattEarlyEulerProfile ((⌊T⌋₊:ℝ)/T)|≤ε/4 →
      prattLcmUpTo ⌊Real.exp ((1-ε)*T)⌋₊∣m := by
  have H := pratt_early_profile_floor_peak.eventually (eventually_ge_nhds (show 1-ε/4<1 by linarith))
  filter_upwards [H,eventually_gt_atTop (0:ℝ)] with T hPeak hT m hm h
  have hF : 1-ε/2≤Real.log (prattLcmReach m:ℝ)/T := by
    have hE := (abs_le.mp h).1
    linarith only [hPeak,hE]
  exact pratt_simultaneous_lcm_of_log_threshold T ε m hT hε.le hm ((le_div_iff₀ hT).mp hF)

#print axioms pratt_early_profile_floor_peak
#print axioms pratt_egps_from_one_time_profile
end
end Pratt
