import Suite.PrattResumeLabelDepthActualSecondMoment

namespace Pratt
open Filter MeasureTheory Set
open scoped Topology Classical
noncomputable section

/-- Identifying the weak law of the actual normalized path statistic
is enough for both kinds of convergence of the original average
depth. The quadratic cost conclusion uses the already verified
actual empirical variance, not a new moment hypothesis on the roots. -/
theorem pratt_actual_depth_limits_from_normalized_weak (H : PrattLabelsExternalH)
    (c : ℕ→ℝ) (hcLim : ∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q)))
    (hc : 0<∑' q,c q) (ν : ProbabilityMeasure ℝ) (β : ℝ)
    (hβ : Tendsto prattLabelActualDepthEmpiricalCenter atTop (𝓝 β))
    (W : Tendsto (prattActualRootMarkLaw (prattLabelNormalizedPathLength (∑' q,c q)))
      atTop (𝓝 ν))
    (I : Integrable (fun x : ℝ=>x^2) (ν:Measure ℝ))
    (S : (∫ x : ℝ,x^2 ∂(ν:Measure ℝ))=2-Real.pi^2/6+β^2) :
    Tendsto (prattActualRootMarkLaw prattLabelCenteredDepth) atTop (𝓝 ν) ∧
    Tendsto (fun u=>prattSquaredW₂ (prattActualRootMarkLaw prattLabelCenteredDepth u:Measure ℝ)
      (ν:Measure ℝ)) atTop (𝓝 0) := by
  let q := 2-Real.pi^2/6+β^2
  let K := |q|+1
  have hK : 0≤K := by unfold K; positivity
  have hU : q<K := by unfold K; linarith [le_abs_self q]
  have E := (pratt_actual_depth_second_moment_limit H β hβ).eventually (Iio_mem_nhds hU)
  have M : ∀ᶠ u in atTop, prattLabelDepthMeanSquare prattLabelCenteredDepth u≤K := by
    filter_upwards [E,pratt_labels_prime_count_real_lower H,eventually_ge_atTop (4:ℝ)]
      with u hE hNu hu
    have hP : (0:ℝ)<(prattLabelExpPrimeCut u).card :=
      (show (0:ℝ)<Real.exp u/(6*u) by positivity).trans_le hNu
    have hQ : (prattLabelExpPrimeCut u).Nonempty := Finset.card_pos.mp (by exact_mod_cast hP)
    have hE' : (∫ x : ℝ,x^2 ∂(prattActualRootMarkLaw prattLabelCenteredDepth u:Measure ℝ))<K := hE
    rw [pratt_actual_root_mark_law_integral _ _ hQ] at hE'
    exact hE'.le
  have hD := pratt_labels_actual_centered_depth_weak_of_normalized H c hcLim hc ν K hK M W
  exact ⟨hD,pratt_actual_depth_W₂_after_identification H ν β hβ hD I S⟩

end
end Pratt

#print axioms Pratt.pratt_actual_depth_limits_from_normalized_weak
