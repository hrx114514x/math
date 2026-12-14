import Suite.PrattResumeLabelRenewalBounds
import Suite.PrattResumeLabelRenewalMass
namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1500000

theorem pratt_label_generic_square_base (Y : ℕ→ℝ) (B : ℝ) (hB : 0<B)
    (hY : ∀ q,q.Prime→|Y q|≤B*Real.log (q:ℝ)) (u : ℝ) (hu : 0≤u) :
    prattLabelRenewalProfile (fun q=>Y q^2) u≤4*B^2*Real.log 2*(1+u) := by
  let N := ⌊Real.exp u⌋₊
  let P := prattLabelExpPrimeCut u
  have hN : 0<N := by
    change 1≤⌊Real.exp u⌋₊
    exact Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_exp_iff.mpr hu)
  have hTheta := pratt_label_theta_linear_bound P N hN (fun p hp=>
    ⟨(Finset.mem_filter.mp hp).2,(Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩)
  have hN' : (N:ℝ)≤Real.exp u := Nat.floor_le (Real.exp_pos _).le
  have hSumm : (∑ q∈P,Y q^2)≤B^2*u*(∑ q∈P,Real.log (q:ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    obtain ⟨hq,hqP⟩:=Finset.mem_filter.mp hq
    have hq₁ : 1≤(q:ℝ) := by exact_mod_cast hqP.one_lt.le
    have hq₀ : 0<(q:ℝ) := by linarith
    have hqU : Real.log (q:ℝ)≤u := by
      rw [←Real.log_exp u]
      exact Real.log_le_log hq₀ ((Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2).trans hN')
    have hL := Real.log_nonneg hq₁
    have hB₂ := sq_nonneg B
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hY q hqP) 2
    rw [sq_abs,mul_pow] at hh
    exact hh.trans (by nlinarith only [mul_nonneg (mul_nonneg hB₂ hL) (show 0≤u-Real.log (q:ℝ) by linarith)])
  change Real.exp (-u)*(∑ q∈P,Y q^2)≤_
  have he : Real.exp (-u)*Real.exp u=1 := by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  calc
    _ ≤ Real.exp (-u)*(B^2*u*((4*Real.log 2)*(N:ℝ))) := mul_le_mul_of_nonneg_left
      (hSumm.trans (mul_le_mul_of_nonneg_left (hTheta.trans_eq (by ring)) (by positivity))) (by positivity)
    _ ≤ Real.exp (-u)*(B^2*u*((4*Real.log 2)*Real.exp u)) := by
      gcongr
    _ = 4*B^2*Real.log 2*u := by
      calc
        _ = (Real.exp (-u)*Real.exp u)*(4*B^2*Real.log 2*u) := by ring
        _ = _ := by rw [he,one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

#print axioms pratt_label_generic_square_base
end
end Pratt
