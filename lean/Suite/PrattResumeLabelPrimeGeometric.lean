import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace Pratt
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1700000

theorem pratt_log_square_power_majorant (q : ℝ) (hq : 1≤q) :
    (Real.log q)^2/(q^2)≤16/q^(3/2:ℝ) := by
  have hp : 0<q := zero_lt_one.trans_le hq
  have H := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp (1/4:ℝ))
  rw [Real.log_rpow hp] at H
  have H' : Real.log q≤4*q^(1/4:ℝ) := by linarith
  have Hsq := pow_le_pow_left₀ (Real.log_nonneg hq) H' 2
  have HE : (4*q^(1/4:ℝ))^2=16*q^(1/2:ℝ) := by
    rw [mul_pow,←Real.rpow_natCast (q^(1/4:ℝ)) 2,←Real.rpow_mul hp.le]
    norm_num
  rw [HE] at Hsq
  calc
    _ ≤ (16*q^(1/2:ℝ))/q^2 := div_le_div_of_nonneg_right Hsq (by positivity)
    _ = _ := by
      rw [mul_div_assoc,←Real.rpow_natCast q 2,←Real.rpow_sub hp]
      norm_num
      simp only [Real.rpow_neg hp.le,div_eq_mul_inv]

/-- Every finite subcollection of the geometric tail beginning at
    exponent two is bounded by four times the first term. -/
theorem pratt_geometric_sparse_tail (K : Finset ℕ) (r : ℝ) (hr : 0≤r) (hr' : r≤3/4)
    (hK : ∀ k∈K,2≤k) :
    ∑ k∈K,r^k≤4*r^2 := by
  classical
  let J := K.image (fun k=>k-2)
  have hJ : ∀ a∈K,∀ b∈K,a-2=b-2→a=b := by
    intro a ha b hb H
    have := hK a ha
    have := hK b hb
    omega
  have HE : ∑ k∈K,r^k=r^2*(∑ k∈J,r^k) := by
    rw [Finset.mul_sum,Finset.sum_image hJ]
    apply Finset.sum_congr rfl
    intro k hk
    have E : 2+(k-2)=k := by have := hK k hk; omega
    exact (by rw [←pow_add,E])
  rw [HE]
  have hS := (summable_geometric_of_lt_one hr (hr'.trans_lt (by norm_num))).sum_le_tsum J
    (fun n _=>pow_nonneg hr _)
  rw [tsum_geometric_of_lt_one hr (hr'.trans_lt (by norm_num))] at hS
  have hB : (1-r)⁻¹≤4 := by
    rw [←one_div]
    apply (div_le_iff₀ (by linarith)).mpr
    linarith
  exact (mul_le_mul_of_nonneg_left (hS.trans hB) (sq_nonneg _)).trans_eq (by ring)

theorem pratt_repeated_prime_single_geometric (q : ℕ) (hq : 2≤q) (K : Finset ℕ)
    (hK : ∀ k∈K,2≤k) :
    ∑ k∈K,1/(q:ℝ)^k≤4/(q:ℝ)^2 := by
  let r := (q:ℝ)⁻¹
  have hq' : (2:ℝ)≤q := by exact_mod_cast hq
  have hr' : r≤3/4 := by
    unfold r
    rw [←one_div]
    apply (div_le_iff₀ (by linarith)).mpr
    linarith
  have H := pratt_geometric_sparse_tail K r (by positivity) hr' hK
  simpa [r,inv_pow,div_eq_mul_inv] using H

theorem pratt_repeated_prime_double_geometric (q : ℕ) (hq : 2≤q) (K : Finset ℕ)
    (hK : ∀ k∈K,2≤k) :
    ∑ k∈K,∑ j∈K,1/(q:ℝ)^(max k j)≤16/(q:ℝ)^2 := by
  let s := Real.sqrt (q:ℝ)
  let r := s⁻¹
  have hq' : (2:ℝ)≤q := by exact_mod_cast hq
  have hs₂ : 4/3≤s := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have hs : 0<s := by linarith
  have hr' : r≤3/4 := by
    unfold r
    rw [←one_div]
    apply (div_le_iff₀ hs).mpr
    linarith
  have hr : 0≤r := inv_nonneg.mpr hs.le
  have H := pratt_geometric_sparse_tail K r hr hr' hK
  have Hsq := pow_le_pow_left₀ (Finset.sum_nonneg (fun n hn=>pow_nonneg hr n)) H 2
  have Hterm (k j : ℕ) : 1/(q:ℝ)^(max k j)≤r^k*r^j := by
    have hExp : k+j≤2*max k j := by omega
    have Hpow := pow_le_pow_right₀ (show (1:ℝ)≤s by linarith) hExp
    rw [pow_add,pow_mul,show s^2=(q:ℝ) from Real.sq_sqrt (by positivity)] at Hpow
    have HH := one_div_le_one_div_of_le (show 0<s^k*s^j by positivity) Hpow
    simpa [r,inv_pow,div_eq_mul_inv,mul_inv,mul_comm] using HH
  calc
    _ ≤ ∑ k∈K,∑ j∈K,r^k*r^j := Finset.sum_le_sum (fun k _=>Finset.sum_le_sum (fun j _=>Hterm k j))
    _ = (∑ k∈K,r^k)^2 := by
      rw [pow_two,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mul_sum]
    _ ≤ (4*r^2)^2 := Hsq
    _ = _ := by
      have E : r^2=1/(q:ℝ) := by
        unfold r
        rw [inv_pow,Real.sq_sqrt (by positivity),one_div]
      rw [E]
      ring

#print axioms pratt_repeated_prime_double_geometric
end
end Pratt
