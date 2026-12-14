import Suite.PrattResumeLabelDepthJointNormalized
namespace Pratt
open Filter MeasureTheory Set
open scoped BigOperators Classical Topology Interval
noncomputable section
set_option maxHeartbeats 1300000

theorem pratt_label_depth_finite_markov (P : Finset ℕ) (f : ℕ→ℝ)
    (hf : ∀ p∈P,0≤f p) (e : ℝ) (he : 0<e) :
    ((((P.filter (fun p=>e<f p)).card:ℝ)/(P.card:ℝ)))≤
        ((∑ p∈P,f p)/(P.card:ℝ))/e := by
  let Q := P.filter (fun p=>e<f p)
  have hQ : Q⊆P := Finset.filter_subset _ _
  have hSum : (Q.card:ℝ)*e≤∑ p∈P,f p := by
    rw [←nsmul_eq_mul,←Finset.sum_const]
    exact (Finset.sum_le_sum (fun p hp=>(Finset.mem_filter.mp hp).2.le)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hQ (fun p hp _=>hf p hp))
  have h := div_le_div_of_nonneg_right ((le_div_iff₀ he).mpr hSum) (Nat.cast_nonneg P.card)
  exact h.trans_eq (by ring)

theorem pratt_labels_depth_joint_tv_in_probability (H : PrattLabelsExternalH) (c : ℕ→ℝ)
    (hc : ∀ q,0≤c q) (hC : Summable c) (hC₁ : 0<∑' q,c q)
    (hTc : ∀ q,Tendsto (fun u=>prattLabelMass u q) atTop (𝓝 (c q))) (e : ℝ) (he : 0<e) :
    Tendsto (fun x : ℝ =>
      let P := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime
      ((P.filter (fun p=>e<prattLabelDepthNormalizedJointError c (Real.log (Real.log x)) p)).card:ℝ)/
        (P.card:ℝ)) atTop (𝓝 0) := by
  have h := (pratt_labels_depth_joint_normalized_source H c hc hC hC₁ hTc).div_const e
  simp only [zero_div] at h
  apply squeeze_zero' (Eventually.of_forall (fun _=>div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) ?_ h
  exact Eventually.of_forall (fun x=>pratt_label_depth_finite_markov _ _
    (fun _ _=>tsum_nonneg (fun _=>tsum_nonneg (fun _=>abs_nonneg _))) e he)

#print axioms pratt_labels_depth_joint_tv_in_probability
end
end Pratt
