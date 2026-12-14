import Suite.FKSSamplingRelativeExpectation
import Suite.FKSSamplingPriceFubini

namespace FKS
open MeasureTheory Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def allRelativePrice (ed : E→Finset V) (h : E→ℝ) (e f : E) : ℝ :=
  if Disjoint (ed e) (ed f) then 0 else linkRelativePrice h e f

theorem all_relative_price_bounds (ed : E→Finset V) (h : E→ℝ) (e f : E) (hF : 0≤h f) :
    0≤allRelativePrice ed h e f ∧ allRelativePrice ed h e f≤1 := by
  unfold allRelativePrice
  split
  · norm_num
  · exact link_relative_price_bounds h e f hF

theorem relative_kernel_indicator_density (ed : E→Finset V) (h : E→ℝ) (e f : E) (p t : ℝ) :
    relativeHighKernel ed h t e f*highPriceDensity p t =
      allRelativePrice ed h e f*((Iic (h f)).indicator (highPriceDensity p) t) := by
  by_cases H : Disjoint (ed e) (ed f)
  · simp [H,relativeHighKernel,allRelativePrice]
  by_cases HF : h f<h e
  · by_cases ht : t≤h f
    · have hte := ht.trans HF.le
      simp [allRelativePrice,H,relativeHighKernel,ht,hte]
    · simp [allRelativePrice,H,relativeHighKernel,ht]
  · simp [relativeHighKernel,allRelativePrice,linkRelativePrice,HF,H]

theorem relative_pair_density_integrable (ed : E→Finset V) (h : E→ℝ) (e f : E) (p u v : ℝ)
    (hu : 0<u) (huv : u≤v) :
    IntervalIntegrable (fun t=>relativeHighKernel ed h t e f*highPriceDensity p t) volume u v := by
  simp_rw [relative_kernel_indicator_density]
  apply IntervalIntegrable.const_mul
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr
  exact (price_density_intervalIntegrable hu huv p).1.indicator measurableSet_Iic

theorem actual_upper_pair_recovered_by_price_levels (ed : E→Finset V) (h : E→ℝ) (e f : E)
    (u p : ℝ) (hu : 0<u) (hu1 : u≤1) (hF : 0≤h f) (hF1 : h f≤1) (hp : 0≤p) :
    pricePairUpper ed h p e f ≤ 2*p*(u^p+
      ∫ t in u..1,relativeHighKernel ed h t e f*highPriceDensity p t) := by
  have HE : pricePairUpper ed h p e f = 2*p*((h f)^p*allRelativePrice ed h e f) := by
    by_cases HD : Disjoint (ed e) (ed f)
    · simp [HD,pricePairUpper,allRelativePrice]
    by_cases HE : h f<h e <;> simp [HD,HE,pricePairUpper,allRelativePrice,linkRelativePrice,mul_assoc]
  rw [HE]
  have ⟨hF0,hF2⟩ := all_relative_price_bounds ed h e f hF
  have H0 := truncated_high_power_bounded hu hu1 hF hF1 hp
  have H1 := mul_le_mul_of_nonneg_right H0 hF0
  have H2 := mul_le_mul_of_nonneg_left hF2 (Real.rpow_nonneg hu.le p)
  simp_rw [relative_kernel_indicator_density ed h e f p]
  rw [intervalIntegral.integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [H1,H2]

theorem relative_price_integral_as_pair_sum (ed : E→Finset V) (h : E→ℝ) (P : Finset E→ℝ)
    (u p : ℝ) (hu : 0<u) (hu1 : u≤1) :
    (∫ t in u..1,independentMean P (highRelativePriceSum ed h t)*highPriceDensity p t)=
      ∑ e,∑ f,marginal P e*marginal P f*
        ∫ t in u..1,relativeHighKernel ed h t e f*highPriceDensity p t := by
  let F (e f : E) (t : ℝ) := marginal P e*marginal P f*
    (relativeHighKernel ed h t e f*highPriceDensity p t)
  have hI (e f : E) : IntervalIntegrable (F e f) volume u 1 :=
    (relative_pair_density_integrable ed h e f p u 1 hu hu1).const_mul _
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
  rw [HE,interval_double_sum_fubini F hI]
  simp only [F,intervalIntegral.integral_const_mul]

#print axioms actual_upper_pair_recovered_by_price_levels
#print axioms relative_price_integral_as_pair_sum
end
end FKS
