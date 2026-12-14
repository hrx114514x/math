import Suite.PrattResumeLabelDepthOrderedSamplingNormalized
import Suite.PrattResumeLabelDepthSamplingCollisionModel
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1200000

theorem pratt_label_depth_sampling_interior_all_tuples (H : PrattLabelsExternalH)
    (k : ℕ) (δ M : ℝ) (hδ : 0<δ) (hδ' : δ<1) (hM : 0≤M) :
    ∃ E : ℝ→ℝ,Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ u : ℝ in atTop, let Q := prattLabelExpPrimeCut u
        ∀ W : PrattPrimeTuple Q k→ℝ, (∀ f,|W f|≤M) →
        let S := prattLabelTupleCutWeight δ u W
        |(∑ p∈Q,∑ f∈(prattPrimeTupleDistinct Q k).filter (fun f=>∀ i,(f i).val∈children p),S f)/
          (Q.card:ℝ) -
            ∑ f,S f/((∏ i,((f i).val-1:ℕ):ℕ):ℝ)|≤E u := by
  obtain ⟨K,hK,h⟩:=pratt_labels_depth_ordered_sampling_normalized H k δ M hδ hδ' hM
  let C : ℝ := (M/δ^k)*((k:ℝ)^2*2*
      (1+(prattLabelMertensError+4*(∑' n : ℕ,1/(n:ℝ)^(3/2:ℝ))))^(k-1))
  let E (u : ℝ) := K*u^(-(1/4:ℝ))+C*Real.exp (-(δ*u))
  have hE : Tendsto E atTop (𝓝 0) := by
    unfold E
    have hA := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).const_mul K
    have hB := Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hδ))
    simpa only [Function.comp_apply,mul_zero,zero_add] using hA.add (hB.const_mul C)
  refine ⟨E,hE,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with u h hu
  intro Q W hW
  let S := prattLabelTupleCutWeight δ u W
  let V (f : PrattPrimeTuple Q k) := S f/((∏ i,((f i).val-1:ℕ):ℕ):ℝ)
  let A := (∑ p∈Q,∑ f∈(prattPrimeTupleDistinct Q k).filter (fun f=>∀ i,(f i).val∈children p),S f)/
          (Q.card:ℝ)
  let R := ∑ f∈prattPrimeTupleDistinct Q k,V f
  let P := ∑ f,V f
  have h₁ : |A-R|≤K*u^(-(1/4:ℝ)) := h W hW
  have h₂ : |R-P|≤C*Real.exp (-(δ*u)) := by
    rw [abs_sub_comm]
    exact (pratt_label_depth_sampling_collision_model k δ u M hδ hu hM W hW).trans_eq (by unfold C; ring)
  change |A-P|≤E u
  have he : A-P=(A-R)+(R-P) := by ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

#print axioms pratt_label_depth_sampling_interior_all_tuples
end
end Pratt
