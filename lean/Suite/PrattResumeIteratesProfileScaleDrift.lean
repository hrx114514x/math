import Suite.PrattResumeIteratesOriginalAllTimeTypical
import Mathlib.Topology.UniformSpace.HeineCantor

namespace Pratt
open Set Filter
open scoped Topology Classical
noncomputable section

theorem pratt_ratio_time_drift {x T V : ℝ}
    (hT : 0<T) (hTV : T≤V) (hx : 0≤x) (hxV : x≤V) :
    0≤x/T-x/V ∧ x/T-x/V≤(V-T)/T := by
  have V0 := hT.trans_le hTV
  have q0 := div_nonneg hx V0.le
  have q1 := (div_le_one V0).mpr hxV
  have d0 := div_nonneg (sub_nonneg.mpr hTV) hT.le
  have E : x/T-x/V=(x/V)*((V-T)/T) := by
    field_simp [hT.ne',V0.ne'] <;> ring
  rw [E]
  exact ⟨mul_nonneg q0 d0,by simpa only [one_mul] using mul_le_mul_of_nonneg_right q1 d0⟩

/-- The genuine late profile is uniformly stable over simultaneous
O(1) ambient log-log scale shifts, even at times far larger than T. -/
theorem pratt_late_profile_time_drift {T V : ℝ} (k : ℕ)
    (hT : 1≤T) (hTV : T≤V) (hk : V<(k:ℝ)) :
    |prattLateEulerProfile V k-prattLateEulerProfile T k|≤2*((V-T)/T) := by
  have T0 : 0<T := by linarith
  have V0 := T0.trans_le hTV
  have k0 := V0.trans hk
  let x := Real.log ((k:ℝ)/V)
  let b := Real.log (V/T)
  let d := (V-T)/T
  have x0 : 0≤x := Real.log_nonneg ((one_le_div V0).mpr hk.le)
  have b0 : 0≤b := Real.log_nonneg ((one_le_div T0).mpr hTV)
  have d0 : 0≤d := div_nonneg (sub_nonneg.mpr hTV) T0.le
  have det : Real.log ((k:ℝ)/T)=x+b := by
    dsimp [x,b]
    rw [Real.log_div k0.ne' T0.ne',Real.log_div k0.ne' V0.ne',Real.log_div V0.ne' T0.ne']
    ring
  have bD : b≤V-T := by
    have H := Real.log_le_sub_one_of_pos (div_pos V0 T0)
    have E : V/T-1=d := by dsimp [d]; field_simp [T0.ne'] <;> ring
    have W := mul_nonneg (sub_nonneg.mpr hTV) (sub_nonneg.mpr hT)
    have D : d≤V-T := (div_le_iff₀ T0).mpr (by nlinarith only [W])
    exact (H.trans_eq E).trans D
  have Q : 1-(x+b)/T≤1-x/V := by
    have F := div_le_div_of_nonneg_left x0 T0 hTV
    have J := div_le_div_of_nonneg_right (le_add_of_nonneg_right b0 : x≤x+b) T0.le
    linarith only [F,J]
  unfold prattLateEulerProfile
  rw [det]
  change |max 0 (1-x/V)-max 0 (1-(x+b)/T)|≤2*d
  rw [abs_of_nonneg (sub_nonneg.mpr (max_le_max le_rfl Q))]
  by_cases h : 1-x/V≤0
  · rw [max_eq_left h,max_eq_left (Q.trans h),sub_self]
    positivity
  · have hX : x≤V := (div_le_one V0).mp (by linarith only [lt_of_not_ge h])
    have H := (pratt_ratio_time_drift T0 hTV x0 hX).2
    have J := div_le_div_of_nonneg_right bD T0.le
    have U : (x+b)/T-x/V≤2*d := by
      rw [add_div]
      linarith only [H,J]
    have B := le_max_right (0:ℝ) (1-(x+b)/T)
    rw [max_eq_right (le_of_not_ge h)]
    linarith only [U,B]

#print axioms pratt_ratio_time_drift
#print axioms pratt_late_profile_time_drift
end
end Pratt
