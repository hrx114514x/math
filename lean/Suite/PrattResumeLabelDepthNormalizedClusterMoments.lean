import Suite.PrattResumeLabelDepthActualSecondMoment
import Suite.PrattResumeWeakBoundedSecondMean

namespace Pratt
open MeasureTheory Filter Set
open scoped Topology BigOperators Classical
noncomputable section

private theorem normalized_mean_abs_le_rms {I : Type*} (P : Finset I) (h : (0:ℝ)<P.card)
    (f : I→ℝ) :
    |(∑ i∈P,f i)/(P.card:ℝ)|≤Real.sqrt ((∑ i∈P,(f i)^2)/(P.card:ℝ)) := by
  have C := Finset.sum_mul_sq_le_sq_mul_sq P f (fun _=>(1:ℝ))
  simp only [mul_one,one_pow,Finset.sum_const,nsmul_eq_mul] at C
  have E : (∑ i∈P,f i)^2≤(∑ i∈P,(f i)^2)*(P.card:ℝ) := by simpa only [mul_one] using C
  apply (Real.le_sqrt (abs_nonneg _) (by positivity)).2
  rw [sq_abs,div_pow]
  apply (div_le_iff₀ (pow_pos h _)).2
  rw [show (∑ i∈P,f i^2)/(P.card:ℝ)*(P.card:ℝ)^2=(∑ i∈P,f i^2)*(P.card:ℝ) by
    field_simp [ne_of_gt h] <;> ring]
  exact E

theorem pratt_actual_normalized_mean_limit (H : PrattLabelsExternalH)
    (c : ℕ→ℝ) (hTc : ∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q)))
    (hc : 0<∑' q,c q) (β : ℝ)
    (hβ : Tendsto prattLabelActualDepthEmpiricalCenter atTop (𝓝 β)) :
    Tendsto (fun u=>∫ x : ℝ,x ∂(prattActualRootMarkLaw
      (prattLabelNormalizedPathLength (∑' q,c q)) u:Measure ℝ)) atTop (𝓝 β) := by
  let B := prattLabelNormalizedPathLength (∑' q,c q)
  let D := prattLabelCenteredDepth
  let cost (u : ℝ) := (∑ p∈prattLabelExpPrimeCut u,(B p-D p)^2)/((prattLabelExpPrimeCut u).card:ℝ)
  have hC : Tendsto cost atTop (𝓝 0) := pratt_labels_depth_true_centering_l2 H c hTc hc
  have hS : Tendsto (fun u=>Real.sqrt (cost u)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hC
  have hD : Tendsto (fun u=>(∫ x : ℝ,x ∂(prattActualRootMarkLaw B u:Measure ℝ))-
        prattLabelActualDepthEmpiricalCenter u) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hS
      (Eventually.of_forall (fun _=>norm_nonneg _)) ?_
    filter_upwards [pratt_labels_prime_count_real_lower H,eventually_ge_atTop (4:ℝ)] with u hN hu
    have hP : (0:ℝ)<(prattLabelExpPrimeCut u).card :=
      (show (0:ℝ)<Real.exp u/(6*u) by positivity).trans_le hN
    have hNE : (prattLabelExpPrimeCut u).Nonempty := Finset.card_pos.mp (by exact_mod_cast hP)
    rw [pratt_actual_root_mark_law_integral _ _ hNE,Real.norm_eq_abs]
    change |(∑ p∈prattLabelExpPrimeCut u,B p)/((prattLabelExpPrimeCut u).card:ℝ)-
      (∑ p∈prattLabelExpPrimeCut u,D p)/((prattLabelExpPrimeCut u).card:ℝ)|≤_
    rw [←sub_div,←Finset.sum_sub_distrib]
    exact normalized_mean_abs_le_rms _ hP (fun p=>B p-D p)
  simpa only [B,sub_add_cancel,zero_add] using hD.add hβ

/-- Every actual normalized-path weak subsequential limit has the same
true mean β and a common finite bound on raw quadratic moments. -/
theorem pratt_actual_normalized_clusters_have_moments (H : PrattLabelsExternalH)
    (c : ℕ→ℝ) (hTc : ∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q)))
    (hc : 0<∑' q,c q) (β : ℝ)
    (hβ : Tendsto prattLabelActualDepthEmpiricalCenter atTop (𝓝 β)) :
    ∃ K : ℝ,0<K ∧ ∀ ν∈PrattRootMarkLimitSet
      (prattLabelNormalizedPathLength (∑' q,c q)),
      Integrable (fun x : ℝ=>x^2) (ν:Measure ℝ) ∧
      (∫ x : ℝ,x^2 ∂(ν:Measure ℝ))≤K ∧ (∫ x : ℝ,x ∂(ν:Measure ℝ))=β := by
  let B := prattLabelNormalizedPathLength (∑' q,c q)
  obtain ⟨K,hK,M⟩ := pratt_labels_depth_marked_second_moment_tight H c hTc hc
  have I : ∀ᶠ u in atTop, (∫ x : ℝ,x^2 ∂(prattActualRootMarkLaw B u:Measure ℝ))≤K := by
    filter_upwards [M,pratt_labels_prime_count_real_lower H,eventually_ge_atTop (4:ℝ)] with u hM hN hu
    have hP : (0:ℝ)<(prattLabelExpPrimeCut u).card :=
      (show (0:ℝ)<Real.exp u/(6*u) by positivity).trans_le hN
    have hNE : (prattLabelExpPrimeCut u).Nonempty := Finset.card_pos.mp (by exact_mod_cast hP)
    rw [pratt_actual_root_mark_law_integral _ _ hNE]
    exact hM.1
  refine ⟨K,hK,?_⟩
  intro ν hν
  obtain ⟨s,hS,W⟩ := hν
  let U (n : ℕ) := prattActualRootMarkLaw B (s n)
  have P : ∀ n,Integrable (fun x : ℝ=>x^2) (U n:Measure ℝ) :=
    fun n=>pratt_actual_root_mark_quadratic_integrable _ _
  have Mu : ∀ᶠ n in atTop,(∫ x : ℝ,x^2 ∂(U n:Measure ℝ))≤K := hS.eventually I
  have Q := pratt_weak_limit_inherits_second_bound U ν K hK.le W P Mu
  have M1 := pratt_weak_mean_of_second_bound U ν K hK.le W P Q.1 Mu Q.2
  have M2 := (pratt_actual_normalized_mean_limit H c hTc hc β hβ).comp hS
  exact ⟨Q.1,Q.2,tendsto_nhds_unique M1 M2⟩

end
end Pratt

#print axioms Pratt.pratt_actual_normalized_mean_limit
#print axioms Pratt.pratt_actual_normalized_clusters_have_moments
