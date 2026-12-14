import Suite.PrattV14LargeLinksLogTail

namespace Pratt
noncomputable section
set_option maxHeartbeats 850000

/-- Explicit parameter order for the manuscript's large-link constant
    1/64: b is large, η is small, and the integral log tilt σ is positive. -/
theorem pratt_long_parameters (B C : ℝ) (hB : 0<B) (hC : 0<C) :
    ∃ b η : ℝ, ∃ σ : ℕ, 30<b ∧ 2*B<b ∧ 0<η ∧ η≤1/4 ∧ 0<σ ∧
      ∀ U≥1,
        2*U≤b*U/2 ∧ 4*Real.log 2≤b*U/2 ∧
        C*(4/((σ:ℝ)*Real.log 2)+5*η/Real.log 2+
          largeLinkLogPotential U ((b*U/2)/2)/Real.log 2)≤1/64 := by
  let a := Real.log 2
  let b := 32+2*B+4*Real.exp (4096*C/a)
  let η := min (1/4:ℝ) (a/(4096*C))
  let σ := ⌈4096*C/a⌉₊
  have ha : 0<a := Real.log_pos (by norm_num)
  have ha1 : a≤1 := by
    have H := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    unfold a
    linarith
  have hb : 32<b := by unfold b; nlinarith [Real.exp_pos (4096*C/a)]
  have hb' : 2*B<b := by unfold b; nlinarith [Real.exp_pos (4096*C/a)]
  have hη : 0<η := lt_min (by norm_num) (by positivity)
  have hη' : η≤1/4 := min_le_left _ _
  have hs : 0<σ := by
    have H : 4096*C/a≤(σ:ℝ) := Nat.le_ceil _
    exact_mod_cast (show (0:ℝ)<σ from (by positivity : 0<4096*C/a).trans_le H)
  refine ⟨b,η,σ,(by norm_num : (30:ℝ)<32).trans hb,hb',hη,hη',hs,?_⟩
  intro U hU
  have hUp : 0<U := by linarith
  have hBu : b≤b*U := by
    have H := mul_le_mul_of_nonneg_left hU (show 0≤b by linarith)
    simpa only [mul_one] using H
  have hB2u : 2*U≤b*U/2 := by
    have HH := mul_le_mul_of_nonneg_right (show (4:ℝ)≤b by linarith) hUp.le
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    convert HH using 1 <;> ring
  have hBa : 4*a≤b*U/2 := by
    calc
      _ ≤ 4 := by have H := mul_le_mul_of_nonneg_left ha1 (show (0:ℝ)≤4 by norm_num); simpa using H
      _ ≤ b/2 := (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
        ((by norm_num : (4:ℝ)*2≤32).trans hb.le)
      _ ≤ _ := div_le_div_of_nonneg_right hBu (by norm_num)
  refine ⟨hB2u,hBa,?_⟩
  have hsR : (0:ℝ)<σ := by exact_mod_cast hs
  have Hpower : C*(4/((σ:ℝ)*a))≤1/1024 := by
    have H := (div_le_iff₀ ha).mp (Nat.le_ceil (4096*C/a) : 4096*C/a≤(σ:ℝ))
    change 4096*C≤(σ:ℝ)*a at H
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (mul_pos hsR ha)).mpr
    linarith only [H]
  have Hharm : C*(5*η/a)≤5/4096 := by
    have HE : η≤a/(4096*C) := min_le_right _ _
    have HH := (le_div_iff₀ (show 0<4096*C by positivity)).mp HE
    rw [←mul_div_assoc]
    apply (div_le_iff₀ ha).mpr
    nlinarith only [HH]
  have hBlog : 4096*C/a≤Real.log (b/4) := by
    apply (Real.le_log_iff_exp_le (div_pos ((by norm_num : (0:ℝ)<32).trans hb) (by norm_num))).mpr
    unfold b
    linarith
  have Htail : C*(largeLinkLogPotential U ((b*U/2)/2)/a)≤1/4096 := by
    have HE : ((b*U/2)/2)/U=b/4 := by field_simp [hUp.ne']; ring
    unfold largeLinkLogPotential
    rw [HE,←one_div,div_div,←mul_div_assoc,mul_one]
    have HP : 0<a*(1+Real.log (b/4)) := mul_pos ha (by linarith [show 0≤4096*C/a by positivity])
    rw [mul_comm a (1+Real.log (b/4))] at HP
    apply (div_le_iff₀ HP).mpr
    have HH := (div_le_iff₀ ha).mp hBlog
    nlinarith only [HH,ha]
  change C*(4/((σ:ℝ)*a)+5*η/a+largeLinkLogPotential U ((b*U/2)/2)/a)≤_
  rw [mul_add,mul_add]
  linarith only [Hpower,Hharm,Htail]

#print axioms pratt_long_parameters
end
end Pratt
