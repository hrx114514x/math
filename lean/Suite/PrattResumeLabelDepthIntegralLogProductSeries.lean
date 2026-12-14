import Suite.PrattResumeLabelDepthIntegralWeightedLog
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology Interval
noncomputable section
set_option maxHeartbeats 1450000

theorem pratt_label_depth_log_product_series (L : ℝ)
    (hζ : HasSum (fun n : ℕ=>1/(n:ℝ)^2) L) :
    (∫ t : ℝ in (0:ℝ)..1,Real.log t*Real.log (1-t))=2-L := by
  let b (n : ℕ) := 1/((n:ℝ)+1)-1/((n:ℝ)+2)
  let m (n : ℕ) := (1/((n:ℝ)+1))/((n:ℝ)+2)^2
  have hTel (N : ℕ) : (∑ n∈Finset.range N,b n)=1-1/((N:ℝ)+1) := by
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ,ih]
      unfold b
      push_cast
      ring
  have hB : HasSum b 1 := by
    rw [Summable.hasSum_iff_tendsto_nat]
    · simpa only [hTel,sub_zero] using tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    · refine summable_of_sum_range_le (fun n=>?_ ) (fun n=>?_ : ∀ n:ℕ,(∑ j∈Finset.range n,b j)≤1)
      · exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
      · rw [hTel]; exact sub_le_self _ (by positivity)
  have hZ : HasSum (fun n : ℕ=>1/((n:ℝ)+2)^2) (L-1) := by
    have H := (hasSum_nat_add_iff (f:=fun n : ℕ=>1/(n:ℝ)^2) (g:=L-1) 2).2
    have H' : HasSum (fun n : ℕ=>1/(n:ℝ)^2) (L-1+∑ i∈Finset.range 2,1/(i:ℝ)^2) := by
      simpa [Finset.sum_range_succ] using hζ
    simpa only [Nat.cast_add,Nat.cast_ofNat] using H H'
  have hM : HasSum m (2-L) := by
    have h := hB.sub hZ
    have he : (fun n : ℕ=>b n-1/((n:ℝ)+2)^2)=m := by
      ext n
      unfold b m
      have hn₁ : (n:ℝ)+1≠0 := by positivity
      have hn₂ : (n:ℝ)+2≠0 := by positivity
      field_simp [hn₁,hn₂]
      ring
    rw [he,show 1-(L-1)=2-L by ring] at h
    exact h
  let μ := volume.restrict (Ioo (0:ℝ) 1)
  let f (n : ℕ) (t : ℝ) := (1/((n:ℝ)+1))*(t^(n+1)*(-Real.log t))
  have hA : ∀ᵐ t ∂μ,t∈Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hEq (g : ℝ→ℝ) : (∫ t : ℝ in (0:ℝ)..1,g t)=∫ t,g t ∂μ := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),←integral_Icc_eq_integral_Ioc,
      integral_Icc_eq_integral_Ioo]
  have hI (n : ℕ) : Integrable (f n) μ := by
    have H := (intervalIntegral.intervalIntegrable_log' (a:=0) (b:=1)).neg
    have H' := H.mul_continuousOn (continuous_id.pow (n+1)).continuousOn
    have H'' : IntervalIntegrable (fun t : ℝ=>t^(n+1)*(-Real.log t)) volume 0 1 := by
      simpa only [mul_comm] using H'
    exact (H''.1.mono_set Ioo_subset_Ioc_self).const_mul _
  have hNorm (n : ℕ) : ∫ t,‖f n t‖ ∂μ=m n := by
    have hN : ∫ t,‖f n t‖ ∂μ=∫ t,f n t ∂μ := by
      apply integral_congr_ae
      filter_upwards [hA] with t ht
      rw [Real.norm_of_nonneg]
      have hl := Real.log_nonpos ht.1.le ht.2.le
      unfold f
      exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg ht.1.le _) (neg_nonneg.mpr hl))
    rw [hN,←hEq]
    unfold f m
    rw [intervalIntegral.integral_const_mul,pratt_label_depth_weighted_log_integral]
    ring
  have hS : Summable (fun n=>∫ t,‖f n t‖ ∂μ) := by simpa only [hNorm] using hM.summable
  have hi := hasSum_integral_of_summable_integral_norm hI hS
  have he (n : ℕ) : ∫ t,f n t ∂μ=m n := by
    rw [←hEq]
    unfold f m
    rw [intervalIntegral.integral_const_mul,pratt_label_depth_weighted_log_integral]
    ring
  simp only [he] at hi
  rw [hEq]
  refine (integral_congr_ae ?_).trans (hi.unique hM)
  filter_upwards [hA] with t ht
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (show |t|<1 by simpa [abs_of_pos ht.1] using ht.2)
  have hF := h.mul_left (-Real.log t)
  have he : (fun n : ℕ=>-Real.log t*(t^(n+1)/(n+1)))=(fun n=>f n t) := by
    ext n; unfold f; ring
  rw [he,show -Real.log t * -Real.log (1-t)=Real.log t*Real.log (1-t) by ring] at hF
  exact hF.tsum_eq.symm

#print axioms pratt_label_depth_log_product_series
end
end Pratt
