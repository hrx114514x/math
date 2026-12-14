import Suite.PrattResumeAPLemma

namespace Pratt
open scoped BigOperators
noncomputable section

def prattLogWeight (σ : ℕ) (q : ℕ) : ℝ :=
    1/((q:ℝ)*(Real.log (q:ℝ))^σ)

/-- The literal weight of every prime successor in the multiplier dyad
    (M,2M] is bounded by the one-factor tilted dyad weight. -/
theorem pratt_dyadic_weight_pointwise (σ q M m : ℕ)
    (hq : 1<q) (hM : 1≤M) (hm : M≤m) :
    prattLogWeight σ (m*q+1)/prattLogWeight σ q ≤
      (1/(M:ℝ))*(Real.log (q:ℝ)/(Real.log (q:ℝ)+Real.log (M:ℝ)))^σ := by
  let r := m*q+1
  let u := Real.log (q:ℝ)
  let v := Real.log (M:ℝ)
  let w := Real.log (r:ℝ)
  have hqp : (1:ℝ)<q := by exact_mod_cast hq
  have hMp : (1:ℝ)≤M := by exact_mod_cast hM
  have hqr : (0:ℝ)<q := by linarith
  have hMr : (0:ℝ)<M := by linarith
  have hu : 0<u := Real.log_pos hqp
  have hv : 0≤v := Real.log_nonneg hMp
  have huv : 0<u+v := by linarith
  have hMul : (M:ℝ)*(q:ℝ)≤(r:ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_right q hm).trans (Nat.le_add_right _ _)
  have hR : (0:ℝ)<r := (mul_pos hMr hqr).trans_le hMul
  have hw : u+v≤w := by
    have H := Real.log_le_log (mul_pos hMr hqr) hMul
    rw [Real.log_mul hMr.ne' hqr.ne',add_comm] at H
    exact H
  have hwp : 0<w := huv.trans_le hw
  have hRatio : (q:ℝ)/(r:ℝ)≤1/(M:ℝ) := by
    apply (div_le_div_iff₀ hR hMr).mpr
    simpa only [one_mul,mul_one,mul_comm] using hMul
  have hTilt : (u/w)^σ ≤ (u/(u+v))^σ :=
    pow_le_pow_left₀ (div_nonneg hu.le hwp.le) (div_le_div_of_nonneg_left hu.le huv hw) _
  have hEq : prattLogWeight σ r/prattLogWeight σ q=((q:ℝ)/(r:ℝ))*(u/w)^σ := by
    unfold prattLogWeight
    change (1/((r:ℝ)*w^σ))/(1/((q:ℝ)*u^σ)) = _
    rw [div_pow]
    field_simp [hR.ne',hqr.ne',hwp.ne',hu.ne']
  rw [hEq]
  exact mul_le_mul hRatio hTilt (pow_nonneg (div_nonneg hu.le hwp.le) _)
    (by positivity)

theorem pratt_dyadic_weight_sum (σ q M : ℕ) (hq : 1<q) (hM : 1≤M) :
    (∑ m ∈ (Finset.Ioc M (2*M)).filter (fun m => (m*q+1).Prime),
      prattLogWeight σ (m*q+1)/prattLogWeight σ q) ≤
      (dyadicPrimeSuccessorCount M q:ℝ)*(1/(M:ℝ))*
        (Real.log (q:ℝ)/(Real.log (q:ℝ)+Real.log (M:ℝ)))^σ := by
  let C := (1/(M:ℝ))*(Real.log (q:ℝ)/(Real.log (q:ℝ)+Real.log (M:ℝ)))^σ
  let S := (Finset.Ioc M (2*M)).filter (fun m => (m*q+1).Prime)
  have hCard : (S.card:ℝ) = (dyadicPrimeSuccessorCount M q:ℝ) := by
    unfold S dyadicPrimeSuccessorCount
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro m _
    split <;> simp_all
  calc
    _ ≤ ∑ m ∈ S,C := Finset.sum_le_sum (fun m hm =>
      pratt_dyadic_weight_pointwise σ q M m hq hM
        (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).1.le)
    _ = (S.card:ℝ)*C := by simp
    _ = _ := by rw [hCard]; unfold C; ring

#print axioms pratt_dyadic_weight_sum
end
end Pratt
