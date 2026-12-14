import Suite.PrattResumeLabelDepthSamplingModelMeasure
import Suite.PrattResumeLabelDepthSamplingInteriorAllTuples
import Suite.PrattResumeLabelDepthMarkedWindowLawBound
import Suite.PrattResumeLabelDepthNoncompactMarkedPower
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical BoundedContinuousFunction BigOperators
noncomputable section
set_option maxHeartbeats 2400000

def prattLabelMarkedInterior (k : ℕ) (δ : ℝ) (x : Fin k→PrattMarkSpace) : Prop :=
  (∀ i,δ≤(x i).1.val) ∧ (∑ i,(x i).1.val)≤1-δ

def prattLabelMarkedSafeDenominator (k : ℕ) (δ : ℝ) (hδ : 0<δ) (i : Fin k) :
    (Fin k→PrattMarkSpace)→ᵇℝ := by
  let G (x : Fin k→PrattMarkSpace) := (max δ (1-∑ j ∈ (Finset.univ.filter (fun j : Fin k => j < i)), (x j).1.val))⁻¹
  have hδ₁ (x : Fin k→PrattMarkSpace) :
      0<max δ (1-∑ j ∈ (Finset.univ.filter (fun j : Fin k => j < i)), (x j).1.val) :=
    hδ.trans_le (le_max_left _ _)
  have hc : Continuous G := by
    apply Continuous.inv₀
    · exact continuous_const.max (continuous_const.sub (continuous_finset_sum _ (fun j _=>
        continuous_subtype_val.comp (continuous_fst.comp (continuous_apply j)))))
    · exact fun x=>(hδ₁ x).ne'
  have hb (x) : |G x|≤δ⁻¹ := by
    unfold G
    rw [abs_of_pos (inv_pos.mpr (hδ₁ x))]
    exact (inv_le_inv₀ (hδ₁ x) hδ).2 (le_max_left _ _)
  exact BoundedContinuousFunction.mkOfBound ⟨G,hc⟩ (2*δ⁻¹) (fun x y=>by
    rw [Real.dist_eq]
    change |G x-G y|≤_
    exact (abs_sub _ _).trans ((add_le_add (hb x) (hb y)).trans_eq (by ring)))

def prattLabelMarkedContinuousInteriorTest (k : ℕ) (δ : ℝ) (hδ : 0<δ)
    (W : (Fin k→PrattMarkSpace)→ᵇℝ) : (Fin k→PrattMarkSpace)→ᵇℝ :=
  W*(∏ i,prattLabelMarkedSafeDenominator k δ hδ i)

theorem pratt_label_marked_continuous_interior_exact (k : ℕ) (δ : ℝ) (hδ : 0<δ)
    (W : (Fin k→PrattMarkSpace)→ᵇℝ) (hW : ∀ x,¬prattLabelMarkedInterior k δ x→W x=0) :
    ∀ x,prattLabelMarkedContinuousInteriorTest k δ hδ W x=
      prattLabelMarkedInteriorTest k δ W x := by
  intro x
  by_cases H : prattLabelMarkedInterior k δ x
  · have hn (i : Fin k) : ∑ j ∈ (Finset.univ.filter (fun j : Fin k => j < i)), (x j).1.val≤∑ j,(x j).1.val :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _=>(x j).1.property.1)
    have he (i : Fin k) : max δ (1-∑ j ∈ (Finset.univ.filter (fun j : Fin k => j < i)), (x j).1.val)=
        1-∑ j ∈ (Finset.univ.filter (fun j : Fin k => j < i)), (x j).1.val :=
      max_eq_right (by linarith only [hn i,H.2])
    unfold prattLabelMarkedInteriorTest
    rw [if_pos (show (∀ i : Fin k, δ ≤ (x i).1.val) ∧ (∑ i, (x i).1.val) ≤ 1-δ from H)]
    have hEval (S : Finset (Fin k)) :
        (∏ i ∈ S, prattLabelMarkedSafeDenominator k δ hδ i) x =
          ∏ i ∈ S, (1 - ∑ j ∈ (Finset.univ.filter (fun j : Fin k => j < i)), (x j).1.val)⁻¹ := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert i S hi hS =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi, BoundedContinuousFunction.mul_apply, hS]
        have hD : prattLabelMarkedSafeDenominator k δ hδ i x =
            (1 - ∑ j ∈ (Finset.univ.filter (fun j : Fin k => j < i)), (x j).1.val)⁻¹ := by
          change (max δ _)⁻¹ = _
          rw [he]
        rw [hD]
    unfold prattLabelMarkedContinuousInteriorTest
    rw [BoundedContinuousFunction.mul_apply, hEval]
  · unfold prattLabelMarkedInteriorTest
    rw [if_neg (show ¬((∀ i : Fin k, δ ≤ (x i).1.val) ∧ (∑ i, (x i).1.val) ≤ 1-δ) from H)]
    simp [prattLabelMarkedContinuousInteriorTest,hW x H]

def prattLabelMarkedSamplingMean (B : ℕ→ℝ) (k : ℕ) (δ u : ℝ)
    (W : (Fin k→PrattMarkSpace)→ℝ) : ℝ :=
  let Q := prattLabelExpPrimeCut u
  let V (f : PrattPrimeTuple Q k) :=
    W (fun i=>(prattLabelMarkedLawPosition u (f i).val,B (f i).val))
  (∑ p∈Q,∑ f∈(prattPrimeTupleDistinct Q k).filter (fun f=>∀ i,(f i).val∈children p),
    prattLabelTupleCutWeight δ u V f)/((Q.card:ℝ))

theorem pratt_label_actual_soft_finite_sample_limit (H : PrattLabelsExternalH)
    (B : ℕ→ℝ) (u : ℕ→ℝ) (hu : Tendsto u atTop atTop) (ν : ProbabilityMeasure PrattMarkSpace)
    (hν : Tendsto (prattLabelNormalizedMarkedLaw B∘u) atTop (𝓝 ν))
    (k : ℕ) (δ : ℝ) (hδ : 0<δ) (hδ' : δ<1)
    (W : (Fin k→PrattMarkSpace)→ᵇℝ) (hW : ∀ x,¬prattLabelMarkedInterior k δ x→W x=0) :
    Tendsto (fun n=>prattLabelMarkedSamplingMean B k δ (u n) W) atTop
      (𝓝 (∫ x,prattLabelMarkedInteriorTest k δ W x ∂Measure.pi (fun _ : Fin k=>(ν:Measure PrattMarkSpace)))) := by
  let A (n : ℕ) := prattLabelMarkedSamplingMean B k δ (u n) W
  let J := ∫ x,prattLabelMarkedInteriorTest k δ W x ∂Measure.pi (fun _ : Fin k=>(ν:Measure PrattMarkSpace))
  let G := prattLabelMarkedContinuousInteriorTest k δ hδ W
  have hG (x) : G x=prattLabelMarkedInteriorTest k δ W x :=
    pratt_label_marked_continuous_interior_exact k δ hδ W hW x
  have hP := pratt_label_actual_real_marked_power_tendsto _ _ hν k
  have hForm := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP G
  simp_rw [hG] at hForm
  have hT :
      Tendsto (fun n=>(prattLabelMarkedTotal (u n)/u n)^k) atTop (𝓝 1) := by
    simpa only [one_pow] using (pratt_label_marked_total_tendsto.comp hu).pow k
  let M (n : ℕ) := (prattLabelMarkedTotal (u n)/u n)^k*
    (∫ x,prattLabelMarkedInteriorTest k δ W x ∂Measure.pi
      (fun _ : Fin k=>(prattLabelNormalizedMarkedLaw B (u n):Measure PrattMarkSpace)))
  have hM : Tendsto M atTop (𝓝 J) := by
    have hh := hT.mul hForm
    simpa [M,J,prattLabelGeneralProbabilityPower] using hh
  obtain ⟨E,hE,hE'⟩ := pratt_label_depth_sampling_interior_all_tuples H k δ ‖W‖ hδ hδ' (norm_nonneg _)
  have hErr : ∀ᶠ n in atTop,|A n-M n|≤E (u n) := by
    filter_upwards [hu.eventually hE',hu.eventually (eventually_ge_atTop (1:ℝ)),
        (pratt_label_marked_total_tendsto.comp hu).eventually (Ioi_mem_nhds (by norm_num : (0:ℝ)<1))] with n hn hu' hZ
    have hp : 0<u n := by linarith
    have hz : 0<prattLabelMarkedTotal (u n) := (div_pos_iff.mp hZ).elim And.left (fun h=>False.elim ((not_lt_of_gt hp) h.2))
    let Q := prattLabelExpPrimeCut (u n)
    let V (f : PrattPrimeTuple Q k) :=
      W (fun i=>(prattLabelMarkedLawPosition (u n) (f i).val,B (f i).val))
    have hV (f) : |V f|≤‖W‖ := BoundedContinuousFunction.norm_coe_le_norm W _
    specialize hn V hV
    have hm := pratt_label_depth_sampling_model_measure B (u n) δ k hp W hz
    exact (show |A n-M n|≤_ from by
      dsimp only at hm
      unfold A M prattLabelMarkedTotal
      rw [←hm]
      exact hn)
  have h0 : Tendsto (fun n=>|A n-M n|) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun _=>abs_nonneg _)) hErr (hE.comp hu)
  have h1 : Tendsto (fun n=>A n-M n) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [sub_zero,Real.norm_eq_abs] using h0
  have h2 := h1.add hM
  simpa only [sub_add_cancel,zero_add] using h2

#print axioms pratt_label_actual_soft_finite_sample_limit
end
end Pratt
