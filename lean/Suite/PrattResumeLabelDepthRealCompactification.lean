import Suite.PrattResumeLabelDepthTightCompactification
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1500000

def prattLabelRealMarkCompactification (x : ℝ) : Icc (-(Real.pi/2)) (Real.pi/2) :=
  Set.inclusion Ioo_subset_Icc_self (Real.tanOrderIso.symm x)

theorem pratt_label_real_mark_compactification_open :
    Topology.IsOpenEmbedding prattLabelRealMarkCompactification := by
  unfold prattLabelRealMarkCompactification
  have h : Topology.IsOpenEmbedding
      (Set.inclusion (Ioo_subset_Icc_self (a:=-(Real.pi/2)) (b:=Real.pi/2))) :=
    Topology.IsOpenEmbedding.inclusion _ (isOpen_Ioo.preimage continuous_subtype_val)
  exact h.comp Real.tanOrderIso.symm.toHomeomorph.isOpenEmbedding

theorem pratt_label_real_mark_law_subsequence {V : Type*}
    [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    (μ : ℕ→ProbabilityMeasure (V×ℝ))
    (hT : ∀ a : ℝ≥0∞,a<1→∃ R : ℝ,
      ∀ᶠ n in atTop,a≤(μ n:Measure (V×ℝ)) (univ×ˢ Icc (-R) R)) :
    ∃ m : ℕ→ℕ,StrictMono m ∧ ∃ ν : ProbabilityMeasure (V×ℝ),Tendsto (μ∘m) atTop (𝓝 ν) := by
  let e : V×ℝ→V×Icc (-(Real.pi/2)) (Real.pi/2) := Prod.map id prattLabelRealMarkCompactification
  have he : Topology.IsOpenEmbedding e :=
    Topology.IsOpenEmbedding.id.prodMap pratt_label_real_mark_compactification_open
  apply pratt_label_tight_probability_open_subsequence e he μ
  intro a ha
  obtain ⟨R,hR⟩:=hT a ha
  exact ⟨univ×ˢ Icc (-R) R,isCompact_univ.prod isCompact_Icc,hR⟩

#print axioms pratt_label_real_mark_law_subsequence
end
end Pratt
