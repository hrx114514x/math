import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic
namespace Pratt
open Filter Set Topology
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1700000

/-- Extend convergence of every fixed soft-interior statistic to the
uncut statistic once the soft statistics capture all probability. -/
theorem pratt_label_soft_exhaustion {ι : Type*} {l : Filter ι}
    (A : ι→ℝ) (Asoft : ℕ→ι→ℝ) (Msoft : ℕ→ι→ℝ)
    (L : ℝ) (Lsoft Psoft : ℕ→ℝ) (C : ℝ) (hC : 0≤C)
    (hA : ∀ k,Tendsto (Asoft k) l (𝓝 (Lsoft k)))
    (hM : ∀ k,Tendsto (Msoft k) l (𝓝 (Psoft k)))
    (hL : Tendsto Lsoft atTop (𝓝 L))
    (hP : Tendsto Psoft atTop (𝓝 1))
    (hErr : ∀ k, ∀ᶠ x in l,|A x-Asoft k x|≤C*(1-Msoft k x)) :
    Tendsto A l (𝓝 L) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hcp : 0 < C + 1 := by positivity
  have hPos : 0<ε/(6*(C+1)) := by positivity
  obtain ⟨k,hk,hk'⟩:= ((hL.eventually (Metric.ball_mem_nhds L (show 0<ε/3 by positivity))).and
    (hP.eventually (Metric.ball_mem_nhds 1 hPos))).exists
  rw [Real.dist_eq] at hk hk'
  have h1 := (hA k).eventually (Metric.ball_mem_nhds _ (show 0<ε/3 by positivity))
  have h2 := (hM k).eventually (Metric.ball_mem_nhds _ hPos)
  filter_upwards [h1,h2,hErr k] with x hxA hxM hxE
  rw [Real.dist_eq] at hxA hxM
  rw [Real.dist_eq]
  have h3 : 1-Msoft k x≤ε/(3*(C+1)) := by
    have a := (abs_lt.mp hk').1
    have b := (abs_lt.mp hxM).1
    linarith only [a,b,show ε/(3*(C+1))=2*(ε/(6*(C+1))) by field_simp [hcp.ne']; ring]
  have h4 : C*(ε/(3*(C+1)))≤ε/3 := by
    rw [show C*(ε/(3*(C+1)))=(ε/3)*(C/(C+1)) by field_simp [hcp.ne']; ring]
    exact (mul_le_mul_of_nonneg_left ((div_le_one hcp).mpr (by linarith))
      (by positivity)).trans_eq (mul_one _)
  have h5 := hxE.trans ((mul_le_mul_of_nonneg_left h3 hC).trans h4)
  have s₁ := abs_sub_le (A x) (Asoft k x) L
  have s₂ := abs_sub_le (Asoft k x) (Lsoft k) L
  linarith only [s₁,s₂,h5,hxA,hk]

#print axioms pratt_label_soft_exhaustion
end
end Pratt
