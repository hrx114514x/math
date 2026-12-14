import Suite.PrattV14LargeLinksSummable

namespace Pratt
open scoped BigOperators
noncomputable section

/-- Quantitative shift from the reciprocal-prime factors to absolutely
    convergent factors at real exponent 1+ε. The coefficient 2 is uniform. -/
theorem pratt_euler_shift_factor (p ε : ℝ) (hp : 2≤p) (hε : 0≤ε) :
    Real.log ((1-(p:ℝ)^(-1-ε))/(1-1/p)) ≤
      2*ε*(Real.log p/p) := by
  have hp0 : 0<p := by linarith
  have hp1 : 0≤Real.log p := Real.log_nonneg (by linarith)
  let A := 1-1/p
  let s := ε*Real.log p
  have hs : 0≤s := by unfold s; positivity
  have hPinv : 1/p≤1/2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hp
  have hA : (1/2:ℝ)≤A := by unfold A; linarith
  have hAp : 0<A := (by norm_num : (0:ℝ)<1/2).trans_le hA
  have hEq : p^(-1-ε)=(1/p)*Real.exp (-s) := by
    rw [Real.rpow_def_of_pos hp0,show Real.log p*(-1-ε)=(-Real.log p)+(-s) by unfold s; ring]
    rw [Real.exp_add,Real.exp_neg,Real.exp_log hp0,one_div]
  have hExp : Real.exp (-s)≤1 := Real.exp_le_one_iff.mpr (by linarith)
  have hδ : 0≤(1/p)*(1-Real.exp (-s)) := mul_nonneg (by positivity) (sub_nonneg.mpr hExp)
  have hδ' : (1/p)*(1-Real.exp (-s))≤s/p := by
    have HE := Real.add_one_le_exp (-s)
    have HH := mul_le_mul_of_nonneg_left (show 1-Real.exp (-s)≤s by linarith) (show 0≤1/p by positivity)
    linarith [show s/p=(1/p)*s by ring]
  have HR : 1-p^(-1-ε)=A+(1/p)*(1-Real.exp (-s)) := by rw [hEq]; unfold A; ring
  have HLog := Real.log_le_sub_one_of_pos (div_pos (add_pos_of_pos_of_nonneg hAp hδ) hAp)
  rw [HR]
  change Real.log ((A+(1/p)*(1-Real.exp (-s)))/A)≤_
  rw [add_div,div_self hAp.ne',add_sub_cancel_left] at HLog
  rw [add_div,div_self hAp.ne']
  calc
    _ ≤ ((1/p)*(1-Real.exp (-s)))/A := HLog
    _ ≤ (s/p)/A := div_le_div_of_nonneg_right hδ' hAp.le
    _ ≤ (s/p)/(1/2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hA
    _ = _ := by unfold s; ring

#print axioms pratt_euler_shift_factor
end
end Pratt
