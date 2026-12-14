import Suite.PrattResumeLabelDepthUncutSampleCore
import Suite.PrattResumeLabelDepthSoftExhaustion
import Suite.PrattResumeLabelDepthSoftSubprob
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical BoundedContinuousFunction ENNReal
noncomputable section
set_option maxHeartbeats 2400000

/-- Actual full finite sample from literal child primes. The model only needs
the normalized finite density and its automatic open-simplex support. -/
theorem pratt_label_actual_uncut_finite_sample_limit (H : PrattLabelsExternalH)
    (B : ℕ → ℝ) (u : ℕ → ℝ) (hu : Tendsto u atTop atTop)
    (ν : ProbabilityMeasure PrattMarkSpace)
    (hν : Tendsto (prattLabelNormalizedMarkedLaw B ∘ u) atTop (𝓝 ν))
    (k : ℕ) (ρ : Measure (Fin k → PrattMarkSpace)) [IsProbabilityMeasure ρ]
    (hρ : ρ = (Measure.pi (fun _ : Fin k => (ν : Measure PrattMarkSpace))).withDensity
        (fun x => ENNReal.ofReal (prattLabelMarkedSimplexDensity k (fun i => (x i).1))))
    (hSupp : ∀ᵐ x ∂ρ, (∀ i,0 < (x i).1.val) ∧ (∑ i,(x i).1.val)<1)
    (hRows : ∀ᶠ n in atTop,
      let Q := prattLabelExpPrimeCut (u n)
      let T (p : ℕ) := (prattPrimeTupleDistinct Q k).filter (fun f => ∀ i,(f i).val ∈ children p)
      0<Q.card ∧ (∀ p∈Q,∀ f∈T p,0≤prattLabelTupleSamplingWeight (u n) f) ∧
      (∀ p∈Q, (∑ f∈T p,prattLabelTupleSamplingWeight (u n) f)≤1))
    (G : (Fin k → PrattMarkSpace) →ᵇ ℝ) :
    Tendsto (fun n => prattLabelUncutMarkedSamplingMean B k (u n) G)
      atTop (𝓝 (∫ x,G x ∂ρ)) := by
  let δ (n : ℕ) : ℝ := 1 / ((n:ℝ)+2)
  have hδ (n) : 0 < δ n := by unfold δ; positivity
  have hδ' (n) : δ n < 1 := by
    unfold δ
    rw [div_lt_one (by positivity : 0 < (n:ℝ)+2)]
    linarith only [show (0:ℝ)≤n by positivity]
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
      (tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2))
  let Asoft (j n : ℕ) := prattLabelMarkedSamplingMean B k (δ j) (u n)
    (prattLabelSampleSoftGateBCF (δ j) k * G)
  let Msoft (j n : ℕ) := prattLabelMarkedSamplingMean B k (δ j) (u n)
    (prattLabelSampleSoftGateBCF (δ j) k * (1 : (Fin k → PrattMarkSpace) →ᵇ ℝ))
  let Lsoft (j : ℕ) := ∫ x,(prattLabelSampleSoftGateBCF (δ j) k * G) x ∂ρ
  let Psoft (j : ℕ) := ∫ x,(prattLabelSampleSoftGateBCF (δ j) k * (1 : (Fin k → PrattMarkSpace) →ᵇ ℝ)) x ∂ρ
  have hA' : ∀ j,Tendsto (Asoft j) atTop (𝓝 (Lsoft j)) := by
    intro j
    have h := pratt_label_actual_soft_finite_sample_limit H B u hu ν hν k (δ j) (hδ j) (hδ' j) _
      (pratt_label_soft_gate_BCF_test_support _ (hδ j) _ G)
    have he := pratt_label_soft_integral_under_tilt k (δ j) (hδ j)
      (Measure.pi (fun _ : Fin k => (ν : Measure PrattMarkSpace))) G
    rw [←hρ] at he
    unfold Lsoft
    rw [← he]
    exact h
  have hM' : ∀ j,Tendsto (Msoft j) atTop (𝓝 (Psoft j)) := by
    intro j
    let one : (Fin k→PrattMarkSpace)→ᵇℝ := 1
    have h := pratt_label_actual_soft_finite_sample_limit H B u hu ν hν k (δ j) (hδ j) (hδ' j)
      (prattLabelSampleSoftGateBCF (δ j) k * one)
      (pratt_label_soft_gate_BCF_test_support (δ j) (hδ j) k one)
    have he := pratt_label_soft_integral_under_tilt k (δ j) (hδ j)
      (Measure.pi (fun _ : Fin k => (ν : Measure PrattMarkSpace))) one
    rw [←hρ] at he
    change Tendsto (Msoft j) atTop (𝓝 (∫ x,(prattLabelSampleSoftGateBCF (δ j) k * one) x ∂ρ))
    rw [← he]
    exact h
  have hL' : Tendsto Lsoft atTop (𝓝 (∫ x,G x ∂ρ)) :=
    pratt_label_soft_tests_tilt_exhaust k ρ hSupp δ hδ hδ0 G
  have hP' : Tendsto Psoft atTop (𝓝 1) := by
    simpa only [Psoft,BoundedContinuousFunction.coe_one, Pi.one_apply,integral_const,Measure.real,
      measure_univ,ENNReal.toReal_one,one_smul] using pratt_label_soft_tests_tilt_exhaust k ρ hSupp δ hδ hδ0 1
  have hE' : ∀ j, ∀ᶠ n in atTop,
      |prattLabelUncutMarkedSamplingMean B k (u n) G - Asoft j n| ≤ ‖G‖ * (1 - Msoft j n) := by
    intro j
    filter_upwards [hRows,hu.eventually (eventually_gt_atTop (0:ℝ))] with n hRow hn
    obtain ⟨hN,hw,hT⟩ := hRow
    unfold Asoft Msoft
    rw [pratt_label_soft_sampling_eq_uncut_gate B k (δ j) (u n) hn (hδ j) G,
      pratt_label_soft_sampling_eq_uncut_gate B k (δ j) (u n) hn (hδ j) 1]
    let Q := prattLabelExpPrimeCut (u n)
    let T (p : ℕ) := (prattPrimeTupleDistinct Q k).filter
      (fun f : PrattPrimeTuple Q k => ∀ i, (f i).val ∈ children p)
    let x (f : PrattPrimeTuple Q k) : Fin k→PrattMarkSpace :=
      fun i=>(prattLabelMarkedLawPosition (u n) (f i).val,B (f i).val)
    let w (_ : ℕ) (f : PrattPrimeTuple Q k) := prattLabelTupleSamplingWeight (u n) f
    let soft (_ : ℕ) (f : PrattPrimeTuple Q k) := prattLabelSampleSoftGate (δ j) k (x f)
    let value (_ : ℕ) (f : PrattPrimeTuple Q k) := G (x f)
    have h := pratt_label_finite_soft_subprob_error Q T w soft value ‖G‖ (norm_nonneg _) hN hw hT
      (fun _ _ f _ => pratt_label_sample_soft_gate_range (δ j) k (x f)) (fun _ _ f _ =>
        by simpa only [Real.norm_eq_abs] using G.norm_coe_le_norm (x f))
    change |((∑ p∈Q, ∑ f∈T p,w p f*value p f)/(Q.card:ℝ)) -
      ((∑ p∈Q, ∑ f∈T p,w p f*(soft p f*value p f))/(Q.card:ℝ))| ≤ ‖G‖ *
        (1-((∑ p∈Q,∑ f∈T p,w p f*(soft p f*1))/(Q.card:ℝ)))
    simpa only [mul_one, mul_assoc] using h
  exact pratt_label_soft_exhaustion (ι := ℕ) (l := atTop)
    (fun n => prattLabelUncutMarkedSamplingMean B k (u n) G) Asoft Msoft _ Lsoft Psoft ‖G‖ (norm_nonneg _)
    hA' hM' hL' hP' hE'

#print axioms pratt_label_actual_uncut_finite_sample_limit

end
end Pratt
