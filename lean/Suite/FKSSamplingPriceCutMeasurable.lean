import Suite.FKSSamplingPriceUpperResum

namespace FKS
open MeasureTheory Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem price_high_is_full_cut_intersection (h : E→ℝ) (τ : ℝ) (s : Finset E) :
    priceHigh h τ s= s∩priceHigh h τ Finset.univ := by
  ext e
  simp [priceHigh]

theorem full_cut_event_measurable (h : E→ℝ) (S : Finset E) :
    MeasurableSet {t:ℝ | priceHigh h t Finset.univ=S} := by
  classical
  have HE : {t:ℝ | priceHigh h t Finset.univ=S} =
      ⋂ e : E,if e∈S then Iic (h e) else Ioi (h e) := by
    ext t
    rw [Set.mem_setOf_eq,Set.mem_iInter]
    constructor
    · intro H e
      by_cases he : e∈S
      · have hp : e∈priceHigh h t Finset.univ := H.symm ▸ he
        simpa [he] using (Finset.mem_filter.mp hp).2
      · have hP : ¬t≤h e := fun hE => he (H ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ e,hE⟩)
        simpa [he] using lt_of_not_ge hP
    · intro H
      ext e
      simp only [priceHigh,Finset.mem_filter,Finset.mem_univ,true_and]
      by_cases he : e∈S
      · simpa [he] using H e
      · have hN : h e<t := by simpa [he] using H e
        exact iff_of_false (not_le.mpr hN) he
  rw [HE]
  apply MeasurableSet.iInter
  intro e
  split
  · exact measurableSet_Iic
  · exact measurableSet_Ioi

theorem weighted_cut_step_integrable (h : E→ℝ) (F : Finset E→ℝ) (p u v : ℝ)
    (hu : 0<u) (huv : u≤v) :
    IntervalIntegrable (fun t=>F (priceHigh h t Finset.univ)*highPriceDensity p t) volume u v := by
  classical
  let G (S : Finset E) (t : ℝ) := F S*
    ({u:ℝ | priceHigh h u Finset.univ=S}).indicator (highPriceDensity p) t
  have H (S : Finset E) : IntervalIntegrable (G S) volume u v := by
    unfold G
    apply IntervalIntegrable.const_mul
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr
    exact (price_density_intervalIntegrable hu huv p).1.indicator (full_cut_event_measurable h S)
  have hSum : (∑ S : Finset E,G S) = (fun t:ℝ=>∑ S : Finset E,G S t) := by
    funext t
    exact Finset.sum_apply t Finset.univ G
  have hI : IntervalIntegrable (fun t=>∑ S : Finset E,G S t) volume u v := by
    rw [← hSum]
    exact IntervalIntegrable.sum (μ:=volume) (a:=u) (b:=v) (f:=G) Finset.univ (fun S _=>H S)
  have hEq : (fun t=>∑ S : Finset E,G S t)=
      (fun t=>F (priceHigh h t Finset.univ)*highPriceDensity p t) := by
    funext t
    rw [Finset.sum_eq_single (priceHigh h t Finset.univ)]
    · simp [G]
    · intro S _ hS
      have hNS : priceHigh h t Finset.univ≠S := Ne.symm hS
      simp [G,Set.indicator_of_not_mem (show t∉{u:ℝ | priceHigh h u Finset.univ=S} from hNS)]
    · simp
  exact hEq ▸ hI

theorem threshold_link_density_integrable (ed : E→Finset V) (h : E→ℝ) (P : Finset E→ℝ)
    (p u v : ℝ) (hu : 0<u) (huv : u≤v) :
    IntervalIntegrable (fun t=>thresholdNontrivialLinks ed h t P*highPriceDensity p t) volume u v := by
  let F (C : Finset E) := independentMean P (fun s t=>nontrivialLinkCount ed (s∩C) (t∩C))
  have H (t : ℝ) : thresholdNontrivialLinks ed h t P=F (priceHigh h t Finset.univ) := by
    unfold thresholdNontrivialLinks
    apply congrArg (independentMean P)
    funext s z
    rw [price_high_is_full_cut_intersection h t s,price_high_is_full_cut_intersection h t z]
  simp_rw [H]
  exact weighted_cut_step_integrable h F p u v hu huv

#print axioms threshold_link_density_integrable
end
end FKS
