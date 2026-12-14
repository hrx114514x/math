import Suite.PrattResumeLabelDepthNormalizedClusterMoments
import Suite.PrattResumeLabelDepthSmoothLimitEndpoint
import Suite.PrattResumeLabelDepthWeakToOriginalLimit

namespace Pratt
open MeasureTheory Set Filter
open scoped Topology BigOperators Classical
noncomputable section

private theorem square_integrable_implies_integrable
    (μ : ProbabilityMeasure ℝ) (H : Integrable (fun x : ℝ=>x^2) (μ:Measure ℝ)) :
    Integrable (fun x : ℝ=>x) (μ:Measure ℝ) := by
  refine ((integrable_const (1:ℝ)).add H).mono' measurable_id.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  change |x|≤1+x^2
  nlinarith only [sq_nonneg (|x|-1/2),sq_abs x]

/-- The half-contraction on the true normalized-path cluster laws
suffices for the original weak and quadratic-transport convergence.
Every compactness, common-moment, and scalar-transfer step is
supplied here by the actual prime-root law. -/
theorem pratt_actual_depth_convergence_from_cluster_half_contraction
    (H : PrattLabelsExternalH)
    (c : ℕ→ℝ) (hTc : ∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q)))
    (hc : 0<∑' q,c q) (β : ℝ)
    (hβ : Tendsto prattLabelActualDepthEmpiricalCenter atTop (𝓝 β))
    (ν : ProbabilityMeasure ℝ)
    (mean : (∫ x : ℝ,x ∂(ν:Measure ℝ))=β)
    (sq : Integrable (fun x : ℝ=>x^2) (ν:Measure ℝ))
    (variance : (∫ x : ℝ,x^2 ∂(ν:Measure ℝ))=2-Real.pi^2/6+β^2)
    (contraction :
      let L := PrattRootMarkLimitSet (prattLabelNormalizedPathLength (∑' q,c q))
      ∀ D : ℝ, 0≤D → (∀ ρ∈L,PrattSmoothLawBound ρ ν D) →
        ∀ ρ∈L,PrattSmoothLawBound ρ ν ((1/2:ℝ)*D)) :
    Tendsto (prattActualRootMarkLaw prattLabelCenteredDepth) atTop (𝓝 ν) ∧
    Tendsto (fun u=>prattSquaredW₂ (prattActualRootMarkLaw prattLabelCenteredDepth u:Measure ℝ)
      (ν:Measure ℝ)) atTop (𝓝 0) := by
  let B := prattLabelNormalizedPathLength (∑' q,c q)
  let L := PrattRootMarkLimitSet B
  obtain ⟨J,hJ,T⟩ := pratt_labels_depth_marked_second_moment_tight H c hTc hc
  have T0 : ∀ᶠ u in atTop,prattLabelDepthMeanSquare B u≤J := T.mono fun _ hu=>hu.1
  have Sub (s : ℕ→ℝ) (hs : Tendsto s atTop atTop) :
      ∃ m : ℕ→ℕ,∃ ρ∈L,Tendsto (prattActualRootMarkLaw B∘s∘m) atTop (𝓝 ρ) := by
    obtain ⟨m,hm,ρ,hρ⟩ := pratt_actual_root_mark_law_subsequence H B J hJ.le T0 s hs
    exact ⟨m,ρ,⟨s∘m,hs.comp hm.tendsto_atTop,hρ⟩,hρ⟩
  have U : L.Nonempty := by
    obtain ⟨_,ρ,hρ,_⟩ := Sub (fun n : ℕ=>(n:ℝ)) tendsto_natCast_atTop_atTop
    exact ⟨ρ,hρ⟩
  obtain ⟨K,_,W⟩ := pratt_actual_normalized_clusters_have_moments H c hTc hc β hβ
  let C := K+(∫ x : ℝ,x^2 ∂(ν:Measure ℝ))
  have bound (ρ) (hρ : ρ∈L) : PrattSmoothLawBound ρ ν C := by
    obtain ⟨I,M,E⟩ := W ρ hρ
    have G := pratt_smooth_law_bound_by_centered_second_moments ρ ν
      (square_integrable_implies_integrable ρ I) (square_integrable_implies_integrable ν sq)
      I sq (E.trans mean.symm)
    intro m
    exact (G m).trans (add_le_add_right M _)
  have Recur (D : ℝ) (hD : ∀ ρ∈L,PrattSmoothLawBound ρ ν D) :
      ∀ ρ∈L,PrattSmoothLawBound ρ ν ((1/2:ℝ)*D) := by
    obtain ⟨ρ₀,hρ₀⟩:=U
    apply contraction D ?_ hD
    have Z := hD ρ₀ hρ₀ prattZeroSmoothTest
    exact (abs_nonneg _).trans Z
  have norm : Tendsto (prattActualRootMarkLaw B) atTop (𝓝 ν) :=
    pratt_smooth_limit_tendsto atTop _ L U Sub ν C (1/2:ℝ) (by norm_num) bound Recur
  exact pratt_actual_depth_limits_from_normalized_weak H c hTc hc ν β hβ norm sq variance

end
end Pratt

#print axioms Pratt.pratt_actual_depth_convergence_from_cluster_half_contraction
