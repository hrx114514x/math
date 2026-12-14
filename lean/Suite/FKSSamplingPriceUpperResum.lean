import Suite.FKSSamplingPriceRecoverPairs

namespace FKS
open MeasureTheory
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem marginal_sum_le_card_bound (P : Finset E→ℝ) (hP : (∑ m,P m)=1)
    (hp : ∀ m,0≤P m) (n : ℕ) (hc : ∀ m,0<P m→m.card≤n) :
    (∑ e,marginal P e)≤(n:ℝ) := by
  rw [← expected_card]
  calc
    _ ≤ ∑ m,P m*(n:ℝ) := Finset.sum_le_sum (fun m _=>by
      by_cases H : P m=0
      · simp [H]
      · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc m (lt_of_le_of_ne (hp m) (Ne.symm H))) (hp m))
    _ = _ := by rw [← Finset.sum_mul,hP,one_mul]

/-- Removes the finite ordered-pair budget from the upper bound on
integrated loss, returning the genuine expected high-link relative price. -/
theorem actual_loss_integral_resummed (ed : E→Finset V) (h : E→ℝ)
    (P : Finset E→ℝ) (hP : (∑ m,P m)=1) (hn : ∀ M,0≤P M)
    (hh : ∀ e,0≤h e) (hh1 : ∀ e,h e≤1) (n : ℕ) (hc : ∀ m,0<P m→m.card≤n)
    (p u : ℝ) (hu : 0<u) (hu1 : u≤1) (hp : 0≤p) (hp2 : p≤1/2) :
    (∫ t in u..1,highLowLoss ed h t P*highPriceDensity p t) ≤
      2*p*((n:ℝ)^2*u^p+∫ t in u..1,independentMean P (highRelativePriceSum ed h t)*highPriceDensity p t) := by
  let z := marginal P
  let I (e f : E) : ℝ := ∫ t in u..1,relativeHighKernel ed h t e f*highPriceDensity p t
  have hM (e : E) : 0≤z e := by
    unfold z marginal
    apply Finset.sum_nonneg
    intro m _
    by_cases H : e∈m <;> simp [H,hn m]
  have hWeight (e f : E) :
      z e*z f*pricePairUpper ed h p e f≤2*p*(z e*z f*u^p+z e*z f*I e f) := by
    have H := mul_le_mul_of_nonneg_left
      (actual_upper_pair_recovered_by_price_levels ed h e f u p hu hu1 (hh f) (hh1 f) hp)
      (mul_nonneg (hM e) (hM f))
    change z e*z f*pricePairUpper ed h p e f≤z e*z f*(2*p*(u^p+I e f)) at H
    exact H.trans_eq (by ring)
  have hZ : (∑ e,∑ f,z e*z f*u^p)≤(n:ℝ)^2*u^p := by
    have hFact : (∑ e,∑ f,z e*z f)=(∑ e,z e)^2 := by
      rw [pow_two,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.mul_sum]
    have hsz := marginal_sum_le_card_bound P hP hn n hc
    have hr : 0≤∑ e,z e := Finset.sum_nonneg (fun e _=>hM e)
    have heq : (∑ e,∑ f,z e*z f*u^p)=(∑ e,∑ f,z e*z f)*u^p := by
      simp only [Finset.sum_mul]
    rw [heq,hFact]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hsz 2) (Real.rpow_nonneg hu.le _)
  have hInt := relative_price_integral_as_pair_sum ed h P u p hu hu1
  change (∫ t in u..1,independentMean P (highRelativePriceSum ed h t)*highPriceDensity p t) =
    ∑ e,∑ f,z e*z f*I e f at hInt
  rw [hInt]
  calc
    _ ≤ ∑ e,∑ f,z e*z f*pricePairUpper ed h p e f :=
      integrate_actual_high_low_loss ed h P hn hh p u 1 hu hu1 hp hp2
    _ ≤ ∑ e,∑ f,2*p*(z e*z f*u^p+z e*z f*I e f) :=
      Finset.sum_le_sum (fun e _=>Finset.sum_le_sum (fun f _=>hWeight e f))
    _ = 2*p*((∑ e,∑ f,z e*z f*u^p)+(∑ e,∑ f,z e*z f*I e f)) := by
      rw [mul_add,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro f _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right hZ _) (by positivity)

#print axioms actual_loss_integral_resummed
end
end FKS
