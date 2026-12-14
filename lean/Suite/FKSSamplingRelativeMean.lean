import Suite.FKSSamplingRelativeExpectation

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem actual_expected_relative_price_bound (ed : E→Finset V) (h : E→ℝ) (τ δ : ℝ)
    (P : Finset E→ℝ) (hp : ∀ m,0≤P m) (hP : (∑ m,P m)=1)
    (n : ℕ) (hcard : ∀ m,0<P m→m.card≤n)
    (hτ : 0<τ) (hδ : 0≤δ) (hh : ∀ e,0≤h e) (hne : ∀ e,(ed e).Nonempty)
    (Bad : Finset E→Prop) (ρ : ℝ) (hρ : sampleBadMass P Bad≤ρ)
    (hTest : ∀ t,0<P t→¬Bad t→∀ e,τ≤h e→
      (∑ j∈insertionMove ed t {e},h j)≤(∑ j∈t,h j)+δ) :
    independentMean P (highRelativePriceSum ed h τ) ≤
      thresholdNontrivialLinks ed h τ P+highLowLoss ed h τ P+(n:ℝ)*δ/τ+(n:ℝ)^2*ρ := by
  classical
  let B (t : Finset E) : ℝ := if Bad t then 1 else 0
  let L (s t : Finset E) := nontrivialLinkCount ed (priceHigh h τ s) (priceHigh h τ t)
  let A := orderedLowBudget ed h τ
  let K : ℝ := (n:ℝ)*δ/τ
  have hKN : 0≤K := div_nonneg (mul_nonneg (Nat.cast_nonneg _) hδ) hτ.le
  have H (s t : Finset E) (hs : 0<P s) (ht : 0<P t) :
      highRelativePriceSum ed h τ s t≤L s t+A s t+K+(n:ℝ)^2*B t := by
    by_cases HB : Bad t
    · have H := high_relative_price_trivial_cap ed h τ s t hh n (hcard s hs) (hcard t ht)
      have hL : 0≤L s t := Finset.sum_nonneg (fun _ _=>Nat.cast_nonneg _)
      have hA := low_budget_nonneg ed h τ s t hτ hh
      change 0≤A s t at hA
      simp only [B,if_pos HB,mul_one]
      linarith only [H,hL,hA,hKN]
    · have HI := high_relative_price_pointwise_bound ed h τ δ s t hτ hδ hh hne
        (fun e he=>hTest t ht HB e (Finset.mem_filter.mp he).2)
      have hca : ((priceHigh h τ s).card:ℝ)≤(n:ℝ) := by
        have hc := (Finset.card_le_card (show priceHigh h τ s⊆s from Finset.filter_subset _ _)).trans (hcard s hs)
        exact_mod_cast hc
      have hCmp : ((priceHigh h τ s).card:ℝ)*δ/τ≤K :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hca hδ) hτ.le
      change highRelativePriceSum ed h τ s t≤L s t+A s t+_ at HI
      simp only [B,if_neg HB,mul_zero,add_zero]
      linarith only [HI,hCmp]
  have HMean : independentMean P (highRelativePriceSum ed h τ)≤
      independentMean P (fun s t=>L s t+A s t+K+(n:ℝ)^2*B t) := by
    unfold independentMean
    apply Finset.sum_le_sum
    intro s _
    apply Finset.sum_le_sum
    intro t _
    by_cases hs : P s=0
    · simp [hs]
    by_cases ht : P t=0
    · simp [ht]
    exact mul_le_mul_of_nonneg_left (H s t (lt_of_le_of_ne (hp s) (Ne.symm hs))
      (lt_of_le_of_ne (hp t) (Ne.symm ht))) (mul_nonneg (hp s) (hp t))
  rw [sample_mean_add,sample_mean_add,sample_mean_add,sample_mean_left P hP,
    sample_mean_scale,independentMean_swap P (fun t _=>B t),sample_mean_left P hP] at HMean
  have HB : (∑ t,P t*B t)=sampleBadMass P Bad := by simp [B,sampleBadMass,mul_ite]
  rw [HB,← Finset.sum_mul,hP,one_mul] at HMean
  change independentMean P (highRelativePriceSum ed h τ)≤
    thresholdNontrivialLinks ed h τ P+highLowLoss ed h τ P+K+(n:ℝ)^2*sampleBadMass P Bad at HMean
  have hE := mul_le_mul_of_nonneg_left hρ (sq_nonneg (n:ℝ))
  exact HMean.trans (by linarith only [hE])

#print axioms actual_expected_relative_price_bound
end
end FKS
