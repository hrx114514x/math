import Suite.FranklV10MaskedUniformPriority

namespace FranklV10MaskedIntegratedBenchmark
open Set MeasureTheory FranklV10MaskedUniformThreshold FranklV10MaskedUniformPriority
noncomputable section
variable {I K : Type*} [Fintype I] [MeasurableSpace K]

/-- Exact Fubini identification of the integrated, inhomogeneous
conditional benchmark mask with the homogeneous Bernoulli law of
the mean threshold. This is the actual D(β) mixture, not a numerical
approximation. -/
theorem integrated_benchmark_mask (μ : Measure K) [IsProbabilityMeasure μ]
    (b : K→ℝ) (hb : Measurable b) (hb₀ : ∀ k,0≤b k) (hb₁ : ∀ k,b k≤1) (v : I→Bool) :
    (∫⁻ t : I→K,∏ i : I,(if v i then ENNReal.ofReal (b (t i))
        else 1-ENNReal.ofReal (b (t i))) ∂(Measure.pi fun _ => μ)) =
      ∏ i : I,(if v i then (∫⁻ k,ENNReal.ofReal (b k) ∂μ) else 1-(∫⁻ k,ENNReal.ofReal (b k) ∂μ)) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow K ℝ I
  let μP := Measure.pi (fun _ : I => μ)
  let μU := Measure.pi (fun _ : I => unitUniform)
  let E : Set ((I→K)×(I→ℝ)) := {w | ∀ i,(w.1 i,w.2 i)∈outcomeEvent b (v i)}
  have hm (i : I) : MeasurableSet (outcomeEvent b (v i)) := by
    have hh : MeasurableSet (successEvent b) := measurableSet_le measurable_snd (hb.comp measurable_fst)
    cases hv : v i <;> simp [outcomeEvent,hv,hh,hh.compl]
  have hE : MeasurableSet E := by
    have he : E=⋂ i : I,(fun w : (I→K)×(I→ℝ) => (w.1 i,w.2 i)) ⁻¹' (outcomeEvent b (v i)) := by
      ext w
      simp [E]
    rw [he]
    apply MeasurableSet.iInter
    intro i
    exact (hm i).preimage (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))
  have hMP : MeasurePreserving e (Measure.pi (fun _ : I => μ.prod unitUniform)) (μP.prod μU) :=
    measurePreserving_arrowProdEquivProdArrow K ℝ I (fun _ => μ) (fun _ => unitUniform)
  have hepre : e ⁻¹' E = Set.pi univ (fun i => outcomeEvent b (v i)) := by
    ext w
    change (∀ i,((w i).1,(w i).2)∈outcomeEvent b (v i)) ↔ _
    simp
  have houter : (μP.prod μU) E =
      ∏ i : I,(if v i then (∫⁻ k,ENNReal.ofReal (b k) ∂μ) else 1-(∫⁻ k,ENNReal.ofReal (b k) ∂μ)) := by
    rw [← hMP.map_eq,Measure.map_apply hMP.measurable hE,hepre]
    exact uniform_priority_comparison_mask μ b hb hb₀ hb₁ v
  rw [← houter,Measure.prod_apply hE]
  apply lintegral_congr
  intro t
  let F : I→Set ℝ := fun i => if v i then Iic (b (t i)) else (Iic (b (t i)))ᶜ
  have hs : (Prod.mk t) ⁻¹' E=Set.pi univ F := by
    ext u
    simp only [mem_preimage,mem_pi,mem_univ,true_implies,E,mem_setOf_eq]
    apply forall_congr'
    intro i
    cases hv : v i <;> simp [F,outcomeEvent,successEvent,hv]
  rw [hs,Measure.pi_pi]
  apply Finset.prod_congr rfl
  intro i _
  have ht := unitUniform_le_fraction (hb₀ (t i)) (hb₁ (t i))
  cases hv : v i
  · simp only [F,hv,Bool.false_eq_true,if_false]
    rw [measure_compl measurableSet_Iic (measure_ne_top _ _),measure_univ,ht]
  · simpa only [F,hv,if_true] using ht.symm

end
end FranklV10MaskedIntegratedBenchmark
#print axioms FranklV10MaskedIntegratedBenchmark.integrated_benchmark_mask
