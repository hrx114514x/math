import Suite.PrattResumeLabelDepthCompactProbabilities
import Mathlib.MeasureTheory.Measure.Portmanteau
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1800000

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

/-- Tightness upgrades compactified subsequences to convergence on the
original open domain; no mass is retained at the boundary. -/
theorem pratt_label_tight_probability_open_subsequence
    (e : X→Y) (he : Topology.IsOpenEmbedding e) (μ : ℕ→ProbabilityMeasure X)
    (hT : ∀ a : ℝ≥0∞,a<1→∃ K : Set X,IsCompact K ∧
      ∀ᶠ n in atTop, a≤(μ n : Measure X) K) :
    ∃ m : ℕ→ℕ,StrictMono m ∧ ∃ ν : ProbabilityMeasure X,Tendsto (μ∘m) atTop (𝓝 ν) := by
  let f (i : ℕ) := (μ i).map he.continuous.measurable.aemeasurable
  obtain ⟨m,hm,L,hL⟩:=pratt_label_probability_measure_subsequence f
  have hMap (i : ℕ) (S : Set X) (hS : MeasurableSet (e '' S)) :
      (f i : Measure Y) (e '' S)=(μ i : Measure X) S := by
    unfold f
    rw [ProbabilityMeasure.map_apply' _ _ hS,Set.preimage_image_eq S he.injective]
  have hSupp : (L : Measure Y) (range e)=1 := by
    refine le_antisymm (measure_mono (subset_univ _) |>.trans_eq measure_univ) ?_
    apply le_of_not_gt
    intro h
    obtain ⟨a,ha,hA⟩:=exists_between h
    obtain ⟨K,hK,hAK⟩:=hT a hA
    have hF : IsClosed (e '' K) := (hK.image he.continuous).isClosed
    have h : ∀ᶠ n in atTop, a≤(μ (m n):Measure X) K := hm.tendsto_atTop.eventually hAK
    have h' : ∀ᶠ n in atTop, a≤((f∘m) n : Measure Y) (e '' K) := by
      filter_upwards [h] with n hn
      simpa only [Function.comp_apply,hMap _ _ hF.measurableSet] using hn
    have hZ := (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hL hF)
    have hAB : a≤(L : Measure Y) (range e) :=
      ((le_limsup_of_frequently_le' h'.frequently).trans hZ).trans (measure_mono (image_subset_range _ _))
    exact (not_le_of_gt ha) hAB
  let ν : ProbabilityMeasure X := ⟨(L:Measure Y).comap e,
    ⟨by rw [he.measurableEmbedding.comap_apply,Set.image_univ,hSupp]⟩⟩
  refine ⟨m,hm,ν,?_⟩
  apply MeasureTheory.tendsto_of_forall_isOpen_le_liminf
  intro G hG
  have hE : IsOpen (e '' G) := he.isOpenMap G hG
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hL hE
  change (L:Measure Y) (e '' G)≤atTop.liminf (fun i=>(f (m i):Measure Y) (e '' G)) at h
  simp_rw [hMap _ _ hE.measurableSet] at h
  have hC : (ν:Measure X) G=(L:Measure Y) (e '' G) := he.measurableEmbedding.comap_apply _ _
  rw [←hC] at h
  have hAux : ENNReal.ofNNReal (liminf (fun i=>(μ (m i)) G) atTop)=
        liminf (ENNReal.ofNNReal ∘ fun i=>(μ (m i)) G) atTop := by
    refine Monotone.map_liminf_of_continuousAt (F:=atTop) ENNReal.coe_mono _ ?_ ?_ ?_
    · exact ENNReal.continuous_coe.continuousAt
    · exact IsBoundedUnder.isCoboundedUnder_ge ⟨1,by simp⟩
    · exact ⟨0,by simp⟩
  apply ENNReal.coe_le_coe.mp
  change ENNReal.ofNNReal (ν G) ≤ ENNReal.ofNNReal (liminf (fun i=>(μ (m i)) G) atTop)
  rw [hAux]
  rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  have HNN : (ENNReal.ofNNReal ∘ fun i=>(μ (m i)) G)=
      (fun i=>(μ (m i):Measure X) G) :=
    funext (fun i=>ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure (μ (m i)) G)
  rw [HNN]
  exact h

#print axioms pratt_label_tight_probability_open_subsequence
end
end Pratt
