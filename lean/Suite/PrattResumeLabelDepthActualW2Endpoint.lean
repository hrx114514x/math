import Suite.PrattResumeLabelDepthActualRootMarkLaw
import Suite.PrattResumeW2EmpiricalTransfer

namespace Pratt
open MeasureTheory Filter
open scoped Topology BigOperators Classical
noncomputable section

theorem pratt_empirical_law_guard_agrees (B : ℕ→ℝ) (u : ℝ) :
    prattUniformActualPrimeMark B u=prattActualRootMarkLaw B u := by
  unfold prattUniformActualPrimeMark prattActualRootMarkLaw
  by_cases Q : (prattLabelExpPrimeCut u).Nonempty
  · rw [dif_pos Q.card_pos,dif_pos Q] <;> rfl
  · have Q' : ¬0<(prattLabelExpPrimeCut u).card := fun h=>Q (Finset.card_pos.mp h)
    rw [dif_neg Q',dif_neg Q]

theorem pratt_actual_root_mark_quadratic_integrable (B : ℕ→ℝ) (u : ℝ) :
    Integrable (fun x : ℝ=>x^2) (prattActualRootMarkLaw B u : Measure ℝ) := by
  rw [←pratt_empirical_law_guard_agrees]
  unfold prattUniformActualPrimeMark
  by_cases H : 0<(prattLabelExpPrimeCut u).card
  · rw [dif_pos H]
    change Integrable (fun x : ℝ=>x^2)
      (prattLabelFiniteAtomicMeasure (prattLabelExpPrimeCut u)
        (fun _=>1/(∑ i∈prattLabelExpPrimeCut u,(1:ℝ))) B)
    rw [prattLabelFiniteAtomicMeasure,integrable_finset_sum_measure]
    intro p hp
    exact integrable_dirac.smul_measure (by simp)
  · rw [dif_neg H]
    exact integrable_dirac

/-- Once the actual normalized-path law has its limit, the scalar
transfer gives quadratic Wasserstein convergence of the actual
centered average depth on the same prime roots. -/
theorem pratt_labels_actual_centered_depth_W₂_of_normalized (H : PrattLabelsExternalH)
    (c : ℕ→ℝ) (hTc : ∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q)))
    (hc : 0<∑' q,c q) (limit : ProbabilityMeasure ℝ)
    (finite : Integrable (fun x : ℝ=>x^2) (limit : Measure ℝ))
    (conv : Tendsto (fun u : ℝ=>prattSquaredW₂
      (prattActualRootMarkLaw (prattLabelNormalizedPathLength (∑' q,c q)) u : Measure ℝ)
      (limit : Measure ℝ)) atTop (𝓝 0)) :
    Tendsto (fun u : ℝ=>prattSquaredW₂ (prattActualRootMarkLaw prattLabelCenteredDepth u : Measure ℝ)
      (limit : Measure ℝ)) atTop (𝓝 0) := by
  have N : ∀ᶠ u : ℝ in atTop,
      (prattQuadraticCouplingCosts (prattUniformActualPrimeMark
          (prattLabelNormalizedPathLength (∑' q,c q)) u : Measure ℝ) (limit : Measure ℝ)).Nonempty :=
    Eventually.of_forall (fun u=>by
      rw [pratt_empirical_law_guard_agrees]
      exact pratt_quadratic_cost_exists _ _ (pratt_actual_root_mark_quadratic_integrable _ _) finite)
  have F := pratt_uniform_actual_prime_depth_W₂_transfer H c hTc hc _ N
    (by simpa only [pratt_empirical_law_guard_agrees] using conv)
  simpa only [pratt_empirical_law_guard_agrees] using F

end
end Pratt

#print axioms Pratt.pratt_labels_actual_centered_depth_W₂_of_normalized
