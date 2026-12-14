import Suite.PrattResumeLabelDepthProbabilityFinitePower
import Suite.PrattResumeLabelDepthPiMapCoordinates
import Suite.PrattResumeLabelDepthFinitePiOpenEmbedding
import Suite.PrattResumeLabelDepthRealCompactification
import Mathlib.MeasureTheory.Measure.Portmanteau
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 2300000

theorem pratt_label_probability_map_open_reflects_weak {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] (e : X→Y) (he : Topology.IsOpenEmbedding e)
    (μ : ℕ→ProbabilityMeasure X) (ν : ProbabilityMeasure X)
    (h : Tendsto (fun n=>(μ n).map he.continuous.measurable.aemeasurable) atTop
      (𝓝 (ν.map he.continuous.measurable.aemeasurable))) :
    Tendsto μ atTop (𝓝 ν) := by
  apply MeasureTheory.tendsto_of_forall_isOpen_le_liminf
  intro G hG
  have hE : IsOpen (e '' G) := he.isOpenMap G hG
  have hL := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hE
  have hMap (p : ProbabilityMeasure X) :
      (p.map he.continuous.measurable.aemeasurable : Measure Y) (e '' G)=(p:Measure X) G := by
    rw [ProbabilityMeasure.map_apply' _ _ hE.measurableSet,Set.preimage_image_eq G he.injective]
  simp_rw [hMap] at hL
  have hAux : ENNReal.ofNNReal (liminf (fun i=>μ i G) atTop)=
        liminf (ENNReal.ofNNReal ∘ fun i=>μ i G) atTop := by
    refine Monotone.map_liminf_of_continuousAt (F:=atTop) ENNReal.coe_mono _ ?_ ?_ ?_
    · exact ENNReal.continuous_coe.continuousAt
    · exact IsBoundedUnder.isCoboundedUnder_ge ⟨1,by simp⟩
    · exact ⟨0,by simp⟩
  apply ENNReal.coe_le_coe.mp
  change ENNReal.ofNNReal (ν G) ≤ ENNReal.ofNNReal (liminf (fun i=>μ i G) atTop)
  rw [hAux,ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  have HNN : (ENNReal.ofNNReal ∘ fun i=>μ i G)=(fun i=>(μ i:Measure X) G) :=
    funext (fun i=>ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure (μ i) G)
  rwa [HNN]

def prattLabelGeneralProbabilityPower {X : Type*} [MeasurableSpace X]
    (μ : ProbabilityMeasure X) (k : ℕ) : ProbabilityMeasure (Fin k→X) :=
  ⟨Measure.pi (fun _ : Fin k=>μ.toMeasure),inferInstance⟩

theorem pratt_label_noncompact_marked_power_tendsto {X Y : Type*}
    [MetricSpace X] [SecondCountableTopology X] [MetricSpace Y] [CompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] (e : X→Y) (he : Topology.IsOpenEmbedding e)
    (μ : ℕ→ProbabilityMeasure X) (ν : ProbabilityMeasure X)
    (h : Tendsto μ atTop (𝓝 ν)) (k : ℕ) :
    Tendsto (fun n=>prattLabelGeneralProbabilityPower (μ n) k) atTop (𝓝 (prattLabelGeneralProbabilityPower ν k)) := by
  let E (z : Fin k→X) (i : Fin k) := e (z i)
  have hE : Topology.IsOpenEmbedding E := pratt_label_finite_pi_open_embedding e he k
  apply pratt_label_probability_map_open_reflects_weak E hE
  have hY := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μ ν h he.continuous
  have hYP := pratt_label_probability_finite_power_tendsto hY k
  have hMap (p : ProbabilityMeasure X) :
      (prattLabelGeneralProbabilityPower p k).map hE.continuous.measurable.aemeasurable=
        prattLabelProbabilityPower (p.map he.continuous.measurable.aemeasurable) k := by
    apply ProbabilityMeasure.toMeasure_injective
    exact pratt_label_measure_pi_map_coordinates (fun _ : Fin k=>p.toMeasure) e he.continuous.measurable
  simp_rw [hMap]
  exact hYP

theorem pratt_label_actual_real_marked_power_tendsto {V : Type*}
    [MetricSpace V] [CompactSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    (μ : ℕ→ProbabilityMeasure (V×ℝ)) (ν : ProbabilityMeasure (V×ℝ))
    (hν : Tendsto μ atTop (𝓝 ν)) (k : ℕ) :
    Tendsto (fun n=>prattLabelGeneralProbabilityPower (μ n) k) atTop (𝓝 (prattLabelGeneralProbabilityPower ν k)) := by
  exact pratt_label_noncompact_marked_power_tendsto (Prod.map id prattLabelRealMarkCompactification)
    (Topology.IsOpenEmbedding.id.prodMap pratt_label_real_mark_compactification_open) μ ν hν k

#print axioms pratt_label_actual_real_marked_power_tendsto
end
end Pratt
