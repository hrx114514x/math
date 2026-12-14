import Suite.PrattResumeLabelDepthMarkedNormalizedMargin
import Mathlib.MeasureTheory.Measure.Portmanteau
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 1700000

theorem pratt_label_marked_limit_first_marginal_cdf (B : ℕ→ℝ) (u : ℕ→ℝ)
    (hu : Tendsto u atTop atTop) (ν : ProbabilityMeasure (Icc (0:ℝ) 1 × ℝ))
    (hν : Tendsto (prattLabelNormalizedMarkedLaw B ∘ u) atTop (𝓝 ν)) (t : ℝ)
    (ht : 0≤t) (ht' : t≤1) :
    (ν : Measure (Icc (0:ℝ) 1×ℝ)) {z | (z.1:ℝ)≤t}=ENNReal.ofReal t := by
  classical
  let M := prattLabelNormalizedMarkedLaw B∘u
  let S (s : ℝ) : Set (Icc (0:ℝ) 1×ℝ) := {z | (z.1:ℝ)≤s}
  let U (s : ℝ) : Set (Icc (0:ℝ) 1×ℝ) := {z | (z.1:ℝ)<s}
  have hcl (s : ℝ) : IsClosed (S s) :=
    isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const
  have hop (s : ℝ) : IsOpen (U s) :=
    isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const
  have hM (s : ℝ) (hs : 0≤s) (hs' : s≤1) :
      Tendsto (fun n=>(M n:Measure (Icc (0:ℝ) 1×ℝ)) (S s)) atTop (𝓝 (ENNReal.ofReal s)) := by
    have H := (pratt_label_marked_normalized_cdf_tendsto B s hs hs').comp hu
    have H' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp H
    have HN (n : ℕ) : ((M n:Measure (Icc (0:ℝ) 1×ℝ)) (S s))≠⊤ := measure_ne_top _ _
    refine H'.congr' (Eventually.of_forall (fun n=>?_))
    change ENNReal.ofReal (((M n:Measure (Icc (0:ℝ) 1×ℝ)) (S s)).toReal)=
      (M n:Measure (Icc (0:ℝ) 1×ℝ)) (S s)
    exact ENNReal.ofReal_toReal (HN n)
  have hL : ENNReal.ofReal t≤(ν : Measure (Icc (0:ℝ) 1×ℝ)) (S t) := by
    have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hν (hcl t)
    rwa [(hM t ht ht').limsup_eq] at h
  refine le_antisymm ?_ hL
  rcases eq_or_lt_of_le ht' with rfl | ht'
  · simpa using (measure_mono (subset_univ (S 1))).trans_eq (measure_univ (μ:=(ν:Measure _)))
  · have hU (s : ℝ) (hs : t<s) (hs' : s≤1) :
        (ν:Measure (Icc (0:ℝ) 1×ℝ)) (S t)≤ENNReal.ofReal s := by
      refine (measure_mono (show S t⊆U s from fun z hz=>hz.trans_lt hs)).trans ?_
      have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν (hop s)
      apply h.trans
      have hMu (n : ℕ) : (M n:Measure (Icc (0:ℝ) 1×ℝ)) (U s)≤
          (M n:Measure (Icc (0:ℝ) 1×ℝ)) (S s) :=
        measure_mono (show U s⊆S s from fun z hz=>show (z.1:ℝ)≤s from le_of_lt hz)
      exact (Filter.liminf_le_liminf (Eventually.of_forall hMu)).trans_eq
        ((hM s (ht.trans hs.le) hs').liminf_eq)
    by_contra h
    have hlt : ENNReal.ofReal t<(ν:Measure (Icc (0:ℝ) 1×ℝ)) (S t) := lt_of_not_ge h
    have hT : t<((ν : Measure (Icc (0:ℝ) 1×ℝ)) (S t)).toReal := by
      have hF := measure_ne_top (ν:Measure _) (S t)
      have H := ENNReal.toReal_strict_mono hF hlt
      simpa only [ENNReal.toReal_ofReal ht] using H
    let a := ((ν : Measure (Icc (0:ℝ) 1×ℝ)) (S t)).toReal
    let s := (t+min 1 a)/2
    have hs₁ : t<s := by unfold s; have H := lt_min ht' hT; linarith
    have hs₂ : s≤1 := by unfold s; linarith [min_le_left (1:ℝ) a]
    have hs₃ : s<a := by unfold s; linarith [min_le_right (1:ℝ) a]
    have hE := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hU s hs₁ hs₂)
    rw [ENNReal.toReal_ofReal (ht.trans hs₁.le)] at hE
    exact (not_le_of_gt hs₃) hE

#print axioms pratt_label_marked_limit_first_marginal_cdf
end
end Pratt
