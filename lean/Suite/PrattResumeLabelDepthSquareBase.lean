import Suite.PrattResumeLabelGenericSquareBase
import Suite.PrattResumeLabelDepthUnrestrictedCalculus
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology Interval
noncomputable section
set_option maxHeartbeats 1400000

theorem pratt_label_depth_square_base_mean (Y : ℕ→ℂ) (B : ℝ) (hB : 0<B)
    (hY : ∀ q,q.Prime → ‖Y q‖≤B^2*Real.log (q:ℝ)^2) (u : ℝ) (hu : 0≤u) :
    ‖prattLabelDepthMean Y u‖≤4*B^2*Real.log 2*(1+u) := by
  let D (p : ℕ) := B*Real.log (p:ℝ)
  let P := prattLabelExpPrimeCut u
  have hSq := pratt_label_generic_square_base D B hB
    (fun q hq=>by unfold D; rw [abs_of_nonneg (mul_nonneg hB.le (Real.log_nonneg (by exact_mod_cast hq.one_lt.le)))]) u hu
  change Real.exp (-u)*(∑ p∈P,(D p)^2)≤4*B^2*Real.log 2*(1+u) at hSq
  have hQ : (∑ p∈P,‖Y p‖)≤∑ p∈P,(D p)^2 := by
    apply Finset.sum_le_sum
    intro p hp
    exact (hY p (Finset.mem_filter.mp hp).2).trans_eq (by unfold D; ring)
  unfold prattLabelDepthMean
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hQ) (by positivity)).trans hSq

theorem pratt_label_depth_square_base_primitive (Y : ℕ→ℂ) (B : ℝ) (hB : 0<B)
    (hY : ∀ q,q.Prime → ‖Y q‖≤B^2*Real.log (q:ℝ)^2) (u : ℝ) (hu : 0≤u) :
    ‖prattLabelDepthPrimitive Y u‖≤(4*B^2*Real.log 2*(1+u))*u := by
  rw [pratt_label_depth_primitive_exact_unrestricted Y u hu]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=u)
    (C:=4*B^2*Real.log 2*(1+u)) ?_).trans_eq (by rw [sub_zero,abs_of_nonneg hu])
  intro v hv
  rw [uIoc_of_le hu] at hv
  exact (pratt_label_depth_square_base_mean Y B hB hY v hv.1.le).trans
    (mul_le_mul_of_nonneg_left (by linarith [hv.2]) (by positivity))

#print axioms pratt_label_depth_square_base_mean
#print axioms pratt_label_depth_square_base_primitive
end
end Pratt
