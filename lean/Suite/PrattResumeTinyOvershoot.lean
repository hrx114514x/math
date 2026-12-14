import Suite.PrattResumeTinyActualWindows

namespace Pratt
noncomputable section
set_option maxHeartbeats 1100000

/-- The first actual tiny edge crossing u⁴ overshoots by at most the
    advertised factor u^(b+1). -/
theorem pratt_tiny_first_frontier_overshoot (q p m : ℕ) (b : ℝ)
    (hq : 1≤q) (hp : 1<p) (hb : 0≤b)
    (hu : (2:ℝ)^b+1≤Real.log (q:ℝ))
    (hPrev : (p:ℝ)/(q:ℝ)<(Real.log (q:ℝ))^4)
    (hLog : Real.log (p:ℝ)≤2*Real.log (q:ℝ))
    (hM : (m:ℝ)≤(Real.log (p:ℝ))^b) :
    ((m*p+1:ℕ):ℝ)/(q:ℝ)≤(Real.log (q:ℝ))^(b+5) := by
  let u := Real.log (q:ℝ)
  have hb₂ : 1≤(2:ℝ)^b := Real.one_le_rpow (by norm_num) hb
  have hu₁ : 1≤u := by change (2:ℝ)^b+1≤u at hu; linarith only [hu,hb₂]
  have hup : 0<u := by linarith
  have hqp : 0<(q:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hq)
  have hQ : (1:ℝ)≤q := by exact_mod_cast hq
  have hMp : 0≤(m:ℝ) := by positivity
  have HP : 0≤Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hp.le)
  have hM' := hM.trans (Real.rpow_le_rpow HP hLog hb)
  have HM : (m:ℝ)+1≤u^(b+1) := by
    have H₁ : (m:ℝ)≤(2:ℝ)^b*u^b := by 
      change (m:ℝ)≤(2*u)^b at hM'
      rwa [Real.mul_rpow (by norm_num) hup.le] at hM'
    have H₂ : 1≤u^b := Real.one_le_rpow hu₁ hb
    have HE : u^(b+1)=u^b*u := by rw [Real.rpow_add hup,Real.rpow_one]
    have HF := mul_le_mul_of_nonneg_right hu (Real.rpow_nonneg hup.le b)
    linarith only [H₁,H₂,HE,HF]
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_one,add_div]
  calc
    _ ≤ (m:ℝ)*u^4+1 := add_le_add
      (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hPrev.le hMp)
      ((div_le_one hqp).mpr hQ)
    _ ≤ ((m:ℝ)+1)*u^4 := by
      have H := one_le_pow₀ hu₁ (n:=4)
      nlinarith only [H]
    _ ≤ u^(b+1)*u^4 := mul_le_mul_of_nonneg_right HM (by positivity)
    _ = _ := by rw [←Real.rpow_natCast u 4,←Real.rpow_add hup]; congr 1; norm_num; ring

#print axioms pratt_tiny_first_frontier_overshoot
end
end Pratt
