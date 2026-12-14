import Suite.FKSSamplingPriceCutMeasurable
import Suite.FKSSamplingRelativeMean

namespace FKS
open Set MeasureTheory
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem high_low_loss_density_integrable (ed : E→Finset V) (h : E→ℝ) (P : Finset E→ℝ)
    (p u v : ℝ) (hh : ∀ e,0≤h e) (hu : 0<u) (huv : u≤v) :
    IntervalIntegrable (fun t=>highLowLoss ed h t P*highPriceDensity p t) volume u v := by
  let F (e f : E) (t : ℝ) := marginal P e*marginal P f*
    (high_low_price_kernel ed h t e f*highPriceDensity p t)
  have HE : (fun t=>highLowLoss ed h t P*highPriceDensity p t) =
      (fun t=>∑ e : E,∑ f : E,F e f t) := by
    funext t
    rw [highLowLoss_is_marginal_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro f _
    simp only [F,mul_assoc]
  rw [HE]
  exact interval_double_sum_integrable F (fun e f=>
    (high_low_pair_density_integrable ed h p u v e f (hh f) hu huv).const_mul _)

theorem actual_relative_density_integrable (ed : E→Finset V) (h : E→ℝ) (P : Finset E→ℝ)
    (p u v : ℝ) (hu : 0<u) (huv : u≤v) :
    IntervalIntegrable (fun t=>independentMean P (highRelativePriceSum ed h t)*highPriceDensity p t)
      volume u v := by
  let F (e f : E) (t : ℝ) := marginal P e*marginal P f*
    (relativeHighKernel ed h t e f*highPriceDensity p t)
  have HE : (fun t=>independentMean P (highRelativePriceSum ed h t)*highPriceDensity p t) =
      (fun t=>∑ e : E,∑ f : E,F e f t) := by
    funext t
    rw [actual_expected_relative_price,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro f _
    simp only [F,mul_assoc]
  rw [HE]
  exact interval_double_sum_integrable F (fun e f=>
    (relative_pair_density_integrable ed h e f p u v hu huv).const_mul _)

theorem positive_price_power_intervalIntegrable (p a b k : ℝ) (ha : 0<a) (hab : a≤b) :
    IntervalIntegrable (fun t:ℝ=>k*t^p) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  apply continuousOn_const.mul
  intro t ht
  exact (Real.hasDerivAt_rpow_const (x:=t) (p:=p) (Or.inl (ha.trans_le ht.1).ne')).continuousAt.continuousWithinAt

theorem price_density_nonnegative {p t : ℝ} (hp : 0≤p) (ht : 0≤t) : 0≤highPriceDensity p t :=
  mul_nonneg hp (Real.rpow_nonneg ht _)

theorem high_low_loss_nonnegative (ed : E→Finset V) (h : E→ℝ) (τ : ℝ) (P : Finset E→ℝ)
    (hτ : 0<τ) (hn : ∀ m,0≤P m) (hh : ∀ e,0≤h e) : 0≤highLowLoss ed h τ P := by
  unfold highLowLoss independentMean
  apply Finset.sum_nonneg
  intro s _
  apply Finset.sum_nonneg
  intro t _
  exact mul_nonneg (mul_nonneg (hn s) (hn t)) (low_budget_nonneg ed h τ s t hτ hh)

theorem threshold_links_nonnegative (ed : E→Finset V) (h : E→ℝ) (τ : ℝ) (P : Finset E→ℝ)
    (hn : ∀ m,0≤P m) : 0≤thresholdNontrivialLinks ed h τ P := by
  unfold thresholdNontrivialLinks independentMean
  apply Finset.sum_nonneg
  intro s _
  apply Finset.sum_nonneg
  intro t _
  exact mul_nonneg (mul_nonneg (hn s) (hn t)) (Finset.sum_nonneg (fun _ _=>Nat.cast_nonneg _))

#print axioms high_low_loss_density_integrable
#print axioms actual_relative_density_integrable
end
end FKS
