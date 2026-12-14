import Suite.PrattResumeLabelDepthActualW2Endpoint
import Suite.PrattResumeLabelDepthWeakTransfer
import Suite.PrattResumeWeakMomentGivesW2

namespace Pratt
open MeasureTheory Filter Set
open scoped Topology BigOperators Classical
noncomputable section

private theorem finite_variance_decomp {I : Type*} (P : Finset I) (hP : (0:ℝ)<P.card)
    (D : I→ℝ) :
    let m := (∑ i∈P,D i)/(P.card:ℝ)
    (∑ i∈P,(D i)^2)/(P.card:ℝ)=
      (∑ i∈P,(D i-m)^2)/(P.card:ℝ)+m^2 := by
  let N : ℝ := P.card
  let m : ℝ := (∑ i∈P,D i)/N
  have hN : N≠0 := ne_of_gt hP
  have hS : ∑ i∈P,D i = m*N := by
    unfold m
    exact (div_mul_cancel₀ _ hN).symm
  have H : ∑ i∈P,(D i-m)^2=(∑ i∈P,(D i)^2)-2*m*(∑ i∈P,D i)+N*m^2 := by
    simp_rw [show ∀ i,(D i-m)^2=(D i)^2-2*m*D i+m^2 by intro i; ring,
      Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
    rfl
  change (∑ i∈P,(D i)^2)/N=(∑ i∈P,(D i-m)^2)/N+m^2
  rw [H,hS]
  field_simp [hN] <;> ring

theorem pratt_actual_depth_second_moment_limit (H : PrattLabelsExternalH) (β : ℝ)
    (center : Tendsto prattLabelActualDepthEmpiricalCenter atTop (𝓝 β)) :
    Tendsto (fun u=>∫ x : ℝ,x^2 ∂(prattActualRootMarkLaw prattLabelCenteredDepth u:Measure ℝ))
      atTop (𝓝 (2-Real.pi^2/6+β^2)) := by
  have V : Tendsto prattLabelActualDepthEmpiricalVariance atTop (𝓝 (2-Real.pi^2/6)) :=
    (pratt_labels_depth_root_variance_limit H).comp Real.tendsto_exp_atTop
  refine (V.add (center.pow 2)).congr' ?_
  filter_upwards [pratt_labels_prime_count_real_lower H,eventually_ge_atTop (4:ℝ)] with u hc hu
  have hP : (0:ℝ)<(prattLabelExpPrimeCut u).card :=
    (show (0:ℝ)<Real.exp u/(6*u) by positivity).trans_le hc
  have hN : (prattLabelExpPrimeCut u).Nonempty := Finset.card_pos.mp (by exact_mod_cast hP)
  rw [pratt_actual_root_mark_law_integral _ _ hN]
  exact (finite_variance_decomp (prattLabelExpPrimeCut u) hP prattLabelCenteredDepth).symm

/-- The terminal transport assertion for the literal empirical
centered mean depth, once its actual weak limit has been identified. -/
theorem pratt_actual_depth_W₂_after_identification (H : PrattLabelsExternalH)
    (ν : ProbabilityMeasure ℝ) (β : ℝ)
    (center : Tendsto prattLabelActualDepthEmpiricalCenter atTop (𝓝 β))
    (W : Tendsto (prattActualRootMarkLaw prattLabelCenteredDepth) atTop (𝓝 ν))
    (I : Integrable (fun x : ℝ=>x^2) (ν:Measure ℝ))
    (M : (∫ x : ℝ,x^2 ∂(ν:Measure ℝ))=2-Real.pi^2/6+β^2) :
    Tendsto (fun u=>prattSquaredW₂ (prattActualRootMarkLaw prattLabelCenteredDepth u:Measure ℝ)
      (ν:Measure ℝ)) atTop (𝓝 0) := by
  refine pratt_weak_moments_imply_squared_W₂ _ _ W
    (pratt_actual_root_mark_quadratic_integrable _) I ?_
  rw [M]
  exact pratt_actual_depth_second_moment_limit H β center

end
end Pratt

#print axioms Pratt.pratt_actual_depth_second_moment_limit
#print axioms Pratt.pratt_actual_depth_W₂_after_identification
