import Suite.PrattResumePressureSparseExceptionRate

namespace Pratt
open scoped BigOperators
noncomputable section

theorem prattSparseBadPowerLabel_exact {p X Y k : ℕ} (p2 : 2≤p) (pX : p≤X) (hk : 1≤k) :
    p∈prattSparseBadPowerLabels X Y k ↔
      p.Prime ∧ ∃ s : ℕ,Y≤s ∧ s.Prime ∧ s^k∣p-1 := by
  classical
  constructor
  · intro h
    obtain ⟨_,hp,s,hS,hs,hD⟩ := Finset.mem_filter.mp h
    exact ⟨hp,s,(Finset.mem_Icc.mp hS).1,hs,hD⟩
  · rintro ⟨hp,s,hY,hs,hD⟩
    have B : s≤s^k := by
      simpa only [pow_one] using Nat.pow_le_pow_right hs.pos hk
    have BP : 0<p-1 := by omega
    have sX := B.trans ((Nat.le_of_dvd BP hD).trans ((Nat.sub_le ..).trans pX))
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨p2,pX⟩,hp,s,Finset.mem_Icc.mpr ⟨hY,sX⟩,hs,hD⟩

/-- The actual high-power exception bound at the sparse manuscript's
scales, for k≥τT and threshold Y≥e^(aT). The reciprocal mass is
at most O(1+log X) exp(−aτT²/2) without an arithmetic distribution input. -/
theorem pratt_sparse_bad_power_quadratic_exponent (X Y k : ℕ)
    (hX : 1≤X) (hY : 2≤Y) (hk : 2≤k) (a τ T : ℝ)
    (ha : 0≤a) (hT : 0≤T) (hτ : 2≤τ*T)
    (hYscale : Real.exp (a*T)≤Y) (hKscale : τ*T≤k) :
    (∑ p∈prattSparseBadPowerLabels X Y k,1/(p:ℝ))≤
      (2*(1+Real.log (X:ℝ)))*Real.exp (-(a*τ*T^2/2)) := by
  have y0 : 0<(Y:ℝ) := by exact_mod_cast (show 0<Y by omega)
  have yy := Real.log_le_log (Real.exp_pos _) hYscale
  rw [Real.log_exp] at yy
  have C : τ*T/2≤(((k-1:ℕ):ℝ)) := by
    rw [Nat.cast_sub (by omega : 1≤k),Nat.cast_one]
    linarith
  have e : a*τ*T^2/2≤(((k-1:ℕ):ℝ))*Real.log (Y:ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left C (mul_nonneg ha hT)
    have h2 := mul_le_mul_of_nonneg_left yy (by positivity : 0≤(((k-1:ℕ):ℝ)))
    calc
      _=(((τ*T)/2)*(a*T)) := by ring
      _≤ (((k-1:ℕ):ℝ))*(a*T) := by simpa only [mul_comm] using h1
      _≤_ := h2
  have B : 1/(Y:ℝ)^(k-1)≤Real.exp (-(a*τ*T^2/2)) := by
    rw [←Real.exp_log y0,←Real.exp_nat_mul,one_div,←Real.exp_neg]
    exact Real.exp_le_exp.mpr (neg_le_neg (by simpa only [Real.exp_log y0] using e))
  have xx := Real.log_nonneg (show (1:ℝ)≤X by exact_mod_cast hX)
  refine (pratt_sparse_bad_power_mass_at_scale X Y k hX hY hk).trans ?_
  have HB := mul_le_mul_of_nonneg_left B (by linarith : 0≤2*(1+Real.log (X:ℝ)))
  linarith

#print axioms pratt_sparse_bad_power_quadratic_exponent
end
end Pratt
