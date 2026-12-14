import Suite.FKSSamplingPriceBand
import Suite.FKSSamplingDirtyMean

namespace FKS
open MeasureTheory Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 380000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem high_low_pair_density_integrable (ed : E→Finset V) (h : E→ℝ) (p u v : ℝ)
    (e f : E) (hb : 0≤h f) (hu : 0<u) (huv : u≤v) :
    IntervalIntegrable (fun t=> high_low_price_kernel ed h t e f*highPriceDensity p t) volume u v := by
  simp_rw [high_low_density_as_price_band ed h p e f hb]
  by_cases HD : Disjoint (ed e) (ed f)
  · simp [HD]
  · simpa only [HD,if_false] using pure_price_band_integrable (h e) (h f) p hu huv

/-- Actual loss, averaged over all finite draws and then integrated over
price levels, is bounded by the exact finite ordered-pair budget. -/
theorem integrate_actual_high_low_loss (ed : E→Finset V) (h : E→ℝ)
    (P : Finset E→ℝ) (hn : ∀ M,0≤P M) (hh : ∀ e,0≤h e)
    (p u v : ℝ) (hu : 0<u) (huv : u≤v) (hp : 0≤p) (hp2 : p≤1/2) :
    (∫ t in u..v,highLowLoss ed h t P*highPriceDensity p t) ≤
      ∑ e,∑ f,marginal P e*marginal P f*pricePairUpper ed h p e f := by
  let F (e f : E) (t : ℝ) :=
    marginal P e*marginal P f*(high_low_price_kernel ed h t e f*highPriceDensity p t)
  have hEq (t : ℝ) : highLowLoss ed h t P*highPriceDensity p t = ∑ e,∑ f,F e f t := by
    rw [highLowLoss_is_marginal_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro f _
    simp only [F,mul_assoc]
  have hInt (e f : E) : IntervalIntegrable (F e f) volume u v :=
    (high_low_pair_density_integrable ed h p u v e f (hh f) hu huv).const_mul _
  have hInt' (e : E) : IntervalIntegrable (fun t=>∑ f,F e f t) volume u v :=
    by
      have HSum : (∑ f : E,F e f) = (fun t:ℝ=> ∑ f : E,F e f t) := by
        funext t
        exact Finset.sum_apply t Finset.univ (F e)
      rw [← HSum]
      exact IntervalIntegrable.sum (μ:=volume) (a:=u) (b:=v) (f:=F e)
        (Finset.univ : Finset E) (fun f _ => hInt e f)
  have hM (e : E) : 0≤marginal P e := by
    unfold marginal
    apply Finset.sum_nonneg
    intro m _
    by_cases H : e∈m
    · simpa only [if_pos H] using hn m
    · simp only [if_neg H,le_refl]
  have hFun : (fun t=>highLowLoss ed h t P*highPriceDensity p t) =
      (fun t=>∑ e : E,∑ f : E,F e f t) := funext hEq
  rw [hFun]
  have hIntSum := intervalIntegral.integral_finset_sum (a:=u) (b:=v) (μ:=volume)
    (s:=Finset.univ) (f:=fun e : E => fun t => ∑ f : E,F e f t) (fun e _=>hInt' e)
  rw [hIntSum]
  apply Finset.sum_le_sum
  intro e _
  have hIntSum' := intervalIntegral.integral_finset_sum (a:=u) (b:=v) (μ:=volume)
    (s:=Finset.univ) (f:=F e) (fun f _=>hInt e f)
  rw [hIntSum']
  apply Finset.sum_le_sum
  intro f _
  change (∫ t in u..v,(marginal P e*marginal P f)*
    (high_low_price_kernel ed h t e f*highPriceDensity p t)) ≤ _
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (actual_price_pair_density_bound ed h p u v e f (hh f) huv hp hp2) (mul_nonneg (hM e) (hM f))

#print axioms integrate_actual_high_low_loss
end
end FKS
