import Suite.PrattResumeAffineDensityBound
import Suite.PrattV14EulerPrimeProduct
import Suite.PrattV14GeometricBandPartition

namespace Pratt
open scoped BigOperators
noncomputable section

/-- For weights k/p, choosing even orders 2(30k+j) keeps the *entire*
    dimension-k band correction bounded by an absolute constant. -/
theorem pratt_weighted_band_correction (J k : ℕ) (B : Fin J→Finset ℕ)
    (hB : ∀ i,(∑ p ∈ B i,(1:ℝ)/(p:ℝ))≤6) :
    (∑ i : Fin J,Real.exp (4*(∑ p ∈ B i,(k:ℝ)/(p:ℝ)))/
      (4:ℝ)^(30*k+i.val)) ≤ 4/3 := by
  have hlog2 : (1/2:ℝ)≤Real.log 2 := by
    have H := Real.log_le_sub_one_of_pos (show (0:ℝ)<(2:ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at H
    linarith
  have hlog4 : 1≤Real.log 4 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
    linarith
  have hKn : (0:ℝ)≤k := by positivity
  have HK : Real.exp (24*(k:ℝ))≤(4:ℝ)^(30*k) := by
    rw [← Real.exp_log (by norm_num : (0:ℝ)<4),←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    have hh := mul_le_mul_of_nonneg_left hlog4 (show 0≤30*(k:ℝ) by positivity)
    nlinarith
  have Hterm (i : Fin J) :
      Real.exp (4*(∑ p ∈ B i,(k:ℝ)/(p:ℝ)))/(4:ℝ)^(30*k+i.val)≤ ((1:ℝ)/4)^i.val := by
    have HH : (∑ p ∈ B i,(k:ℝ)/(p:ℝ))≤6*(k:ℝ) := by
      have HE : (∑ p ∈ B i,(k:ℝ)/(p:ℝ))=(k:ℝ)*∑ p∈B i,1/(p:ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _=> by ring)
      rw [HE,mul_comm (6:ℝ)]
      exact mul_le_mul_of_nonneg_left (hB i) hKn
    calc
      _ ≤ (4:ℝ)^(30*k)/(4:ℝ)^(30*k+i.val) :=
        div_le_div_of_nonneg_right
          ((Real.exp_le_exp.mpr (by linarith)).trans HK) (by positivity)
      _ = _ := by rw [pow_add,div_pow,one_pow]; field_simp
  calc
    _ ≤ ∑ i : Fin J,((1:ℝ)/4)^i.val := Finset.sum_le_sum (fun i _=>Hterm i)
    _ = ∑ i∈Finset.range J,((1:ℝ)/4)^i := Fin.sum_univ_eq_sum_range _ J
    _ ≤ _ := by
      have H := finite_geometric_inverse_bound ((1:ℝ)/4) (by norm_num) (by norm_num) J
      rwa [show (1-(1:ℝ)/4)⁻¹=4/3 by norm_num] at H

#print axioms pratt_weighted_band_correction
end
end Pratt
