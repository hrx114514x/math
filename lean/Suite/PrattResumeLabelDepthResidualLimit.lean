import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic
namespace Pratt
open Filter Set Topology
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1600000

/-- First suppress all small marks at a fixed threshold, then let the
true sampled residual vanish as the number of observed marks grows. -/
theorem pratt_label_residual_truncation_limit (A : ℝ) (L R : ℕ→ℝ) (S : ℝ→ℝ)
    (C₁ C₂ : ℝ) (hC₁ : 0≤C₁) (hC₂ : 0≤C₂)
    (hR : Tendsto R atTop (𝓝 0)) (hS : Tendsto S (𝓝[>] (0:ℝ)) (𝓝 0))
    (hB : ∀ k δ,0<δ→δ≤1/2→|A-L k|≤C₁*S δ+(C₂/δ)*R k) :
    Tendsto L atTop (𝓝 A) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hT : Tendsto (fun δ=>C₁*S δ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using hS.const_mul C₁
  have hI : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ),δ∈Ioo 0 (1/2) := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨δ,hδ,hδ'⟩ := (hI.and (hT.eventually (Iio_mem_nhds (show 0<ε/2 by positivity)))).exists
  have hA : C₁*S δ<ε/2 := hδ'
  have hR' : Tendsto (fun k=>(C₂/δ)*R k) atTop (𝓝 0) := by
    simpa only [mul_zero] using hR.const_mul (C₂/δ)
  filter_upwards [hR'.eventually (Iio_mem_nhds (show 0<ε/2 by positivity))] with k hk
  rw [Real.dist_eq,abs_sub_comm]
  exact (hB k δ hδ.1 hδ.2.le).trans_lt (by linarith)

#print axioms pratt_label_residual_truncation_limit
end
end Pratt
