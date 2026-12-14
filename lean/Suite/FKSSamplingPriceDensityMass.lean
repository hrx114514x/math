import Suite.FKSSamplingPriceBand

namespace FKS
open MeasureTheory Set
noncomputable section

theorem price_density_intervalIntegrable {u v : ℝ} (hu : 0<u) (huv : u≤v) (p : ℝ) :
    IntervalIntegrable (highPriceDensity p) volume u v := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le huv]
  unfold highPriceDensity
  apply continuousOn_const.mul
  intro t ht
  exact (Real.hasDerivAt_rpow_const (x:=t) (p:=p-1)
    (Or.inl (hu.trans_le ht.1).ne')).continuousAt.continuousWithinAt

theorem price_density_mass {u v : ℝ} (hu : 0<u) (huv : u≤v) (p : ℝ) :
    (∫ t in u..v,highPriceDensity p t)=v^p-u^p := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ (price_density_intervalIntegrable hu huv p)
  intro t ht
  rw [uIcc_of_le huv] at ht
  exact Real.hasDerivAt_rpow_const (Or.inl (hu.trans_le ht.1).ne')

/-- This uses the genuine normalized price-density mass, not Lebesgue
length alone. The final short-band lower bound is p/(4n). -/
theorem short_price_band_has_mass {n p : ℝ} (hn : 1≤n) (hp : 0≤p) (hp1 : p≤1) :
    p/(4*n)≤∫ t in (1/(4*n))..(1/(2*n)),highPriceDensity p t := by
  let a : ℝ := 1/(4*n)
  let b : ℝ := 1/(2*n)
  have Hn : 0<n := by linarith
  have ha : 0<a := by dsimp [a]; positivity
  have hab : a≤b := by
    dsimp [a,b]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hb : b≤1 := by
    dsimp [b]
    exact (div_le_iff₀ (show 0<2*n by positivity)).2 (by linarith)
  have H (t : ℝ) (ht : t∈Icc a b) : p≤highPriceDensity p t := by
    have hT : 0<t := ha.trans_le ht.1
    have h₁ : t≤1 := ht.2.trans hb
    have H₀ : t^(0:ℝ)≤t^(p-1) :=
      Real.rpow_le_rpow_of_exponent_ge hT h₁ (by linarith)
    rw [Real.rpow_zero] at H₀
    unfold highPriceDensity
    simpa only [mul_one] using mul_le_mul_of_nonneg_left H₀ hp
  change p/(4*n)≤∫ t in a..b,highPriceDensity p t
  calc
    _ = ∫ _t in a..b,p := by
      rw [intervalIntegral.integral_const,smul_eq_mul]
      dsimp [a,b]
      field_simp <;> ring
    _ ≤ _ := intervalIntegral.integral_mono_on hab (by simp)
      (price_density_intervalIntegrable ha hab p) H

theorem truncated_high_power_bounded {u b p : ℝ} (hu : 0<u) (hu1 : u≤1)
    (hb : 0≤b) (hb1 : b≤1) (hp : 0≤p) :
    b^p≤u^p+∫ t in u..1,(Iic b).indicator (highPriceDensity p) t := by
  by_cases H : u≤b
  · change b^p ≤ u^p+∫ t in u..1,{x : ℝ | x≤b}.indicator (highPriceDensity p) t
    rw [intervalIntegral.integral_indicator (show b∈Icc u 1 from ⟨H,hb1⟩),
      price_density_mass hu H]
    linarith only []
  have hZ : (∫ t in u..1,(Iic b).indicator (highPriceDensity p) t)=0 := by
    apply intervalIntegral.integral_zero_ae
    refine Filter.Eventually.of_forall (fun t ht=>?_ )
    rw [uIoc_of_le hu1] at ht
    exact Set.indicator_of_not_mem (show t∉Iic b from
      fun h=>H (ht.1.le.trans h)) _
  rw [hZ,add_zero]
  exact Real.rpow_le_rpow hb (not_le.mp H).le hp

theorem price_tail_constant_bound {u ξ p : ℝ} (hu : 0<u) (hu1 : u≤1)
    (hξ : 0≤ξ) (hξu : ξ≤u) (hp : 0≤p) (hp2 : p≤1/2) :
    (∫ t in u..1,ξ*p*t^(p-2))≤u^p := by
  have H : (fun t : ℝ=>ξ*p*t^(p-2)) = (fun t=> (ξ/u)*(u*p*t^(p-2))) := by
    funext t
    field_simp <;> ring
  simp_rw [congrFun H]
  rw [intervalIntegral.integral_const_mul,high_low_price_interval_integral hu hu1 (by linarith)]
  have huP := (Real.rpow_pos_of_pos hu p).le
  have hq : 0<1-p := by linarith only [hp2]
  have hB : 0≤p/(1-p)*u^p := mul_nonneg (div_nonneg hp hq.le) huP
  have hC : p/(1-p)≤1 := (div_le_iff₀ (by linarith : 0<1-p)).2 (by linarith)
  calc
    _ ≤ (ξ/u)*(p/(1-p)*u^p*1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (by linarith [Real.rpow_nonneg (div_nonneg hu.le (by norm_num : (0:ℝ)≤1)) (1-p)]) hB)
        (div_nonneg hξ hu.le)
    _ ≤ 1*(p/(1-p)*u^p*1) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hu).2 (by simpa using hξu)) (by simpa only [mul_one] using hB)
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hC huP

#print axioms short_price_band_has_mass
#print axioms truncated_high_power_bounded
#print axioms price_tail_constant_bound
end
end FKS
