import Suite.PrattResumeLabelDepthActualRootMarkLaw
import Suite.PrattResumeLabelDepthActualRootVariance
import Suite.PrattResumeBinaryW2

namespace Pratt
open Filter MeasureTheory Set
open scoped Classical Topology BigOperators
noncomputable section

def prattLabelLiteralPrimeCut (x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime

def prattLabelDepthRealCutLaw (x : ℝ) : ProbabilityMeasure ℝ :=
  let Q := prattLabelLiteralPrimeCut x
  if h : Q.Nonempty then
    prattLabelFiniteAtomicProbability Q (fun _=>1) prattLabelCenteredDepth
     (fun _ _=>zero_le_one) (by
       rw [Finset.sum_const,nsmul_eq_mul,mul_one]
       exact_mod_cast h.card_pos)
  else ⟨Measure.dirac 0,⟨Measure.dirac_apply_of_mem (mem_univ _)⟩⟩

def prattLabelDepthRealCutVariance (x : ℝ) : ℝ :=
  let P := prattLabelLiteralPrimeCut x
  let m := (∑ p∈P,prattLabelCenteredDepth p)/(P.card:ℝ)
  (∑ p∈P,(prattLabelCenteredDepth p-m)^2)/(P.card:ℝ)

theorem pratt_label_actual_depth_real_cut_law_eq {x : ℝ} (hx : 0<x) :
    prattActualRootMarkLaw prattLabelCenteredDepth (Real.log x)=prattLabelDepthRealCutLaw x := by
  unfold prattActualRootMarkLaw prattLabelDepthRealCutLaw prattLabelLiteralPrimeCut prattLabelExpPrimeCut
  simp only [Real.exp_log hx]

theorem pratt_label_actual_depth_real_cut_integral (x : ℝ)
    (hQ : (prattLabelLiteralPrimeCut x).Nonempty) (F : ℝ→ℝ) :
    (∫ z,F z ∂(prattLabelDepthRealCutLaw x:Measure ℝ)) =
      (∑ p∈prattLabelLiteralPrimeCut x,F (prattLabelCenteredDepth p))/
      ((prattLabelLiteralPrimeCut x).card:ℝ) := by
  unfold prattLabelDepthRealCutLaw
  rw [dif_pos hQ,pratt_label_finite_atomic_probability_integral]
  simp [nsmul_eq_mul]

def PrattLabelDepthOriginalRealCutLimit (ν : ProbabilityMeasure ℝ) : Prop :=
  Tendsto prattLabelDepthRealCutLaw atTop (𝓝 ν) ∧
  Tendsto prattLabelDepthRealCutVariance atTop (𝓝 (2-Real.pi^2/6)) ∧
  Tendsto (fun x=>prattSquaredW₂ (prattLabelDepthRealCutLaw x:Measure ℝ) (ν:Measure ℝ))
    atTop (𝓝 0) ∧
  Tendsto (fun x=>Real.sqrt (prattSquaredW₂ (prattLabelDepthRealCutLaw x:Measure ℝ) (ν:Measure ℝ)))
    atTop (𝓝 0)

/-- All three literal real-cutoff conclusions. Composition changes
the cutoff itself, not the centering log-log of each prime. -/
theorem pratt_label_actual_depth_real_cut_limits_from_log_cut
    (H : PrattLabelsExternalH) (ν : ProbabilityMeasure ℝ)
    (W : Tendsto (prattActualRootMarkLaw prattLabelCenteredDepth) atTop (𝓝 ν))
    (V : Tendsto (fun u=>prattSquaredW₂ (prattActualRootMarkLaw prattLabelCenteredDepth u:Measure ℝ)
      (ν:Measure ℝ)) atTop (𝓝 0)) :
    PrattLabelDepthOriginalRealCutLimit ν := by
  have hW : Tendsto prattLabelDepthRealCutLaw atTop (𝓝 ν) := by
    refine (W.comp Real.tendsto_log_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact pratt_label_actual_depth_real_cut_law_eq hx
  have hS : Tendsto (fun x=>prattSquaredW₂ (prattLabelDepthRealCutLaw x:Measure ℝ) (ν:Measure ℝ))
      atTop (𝓝 0) := by
    refine (V.comp Real.tendsto_log_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    dsimp only [Function.comp_apply]
    rw [pratt_label_actual_depth_real_cut_law_eq hx]
  have hV : Tendsto prattLabelDepthRealCutVariance atTop (𝓝 (2-Real.pi^2/6)) :=
    pratt_labels_depth_root_variance_limit H
  exact ⟨hW,hV,hS,by simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hS⟩

#print axioms pratt_label_actual_depth_real_cut_integral
#print axioms pratt_label_actual_depth_real_cut_limits_from_log_cut
end
end Pratt
