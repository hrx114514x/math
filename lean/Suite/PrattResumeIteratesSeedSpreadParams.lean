import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Tactic

namespace Pratt
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 5000000

private theorem pratt_seed_spread_phase_neighborhood (r γ : ℝ) (hr : 0<r)
    (hF : γ<r*(1-Real.log r)) :
    ∃ ρ : ℝ, 0<ρ ∧ ∀ w d : ℝ, |w-1/r|<ρ → |d|<ρ →
      0<w+d ∧ 0<1+Real.log (w+d)-γ*w := by
  let p : ℝ×ℝ := (1/r,0)
  let U : ℝ×ℝ→ℝ := fun x=>x.1+x.2
  let V : ℝ×ℝ→ℝ := fun x=>1+Real.log (U x)-γ*x.1
  have hU : 0<U p := by dsimp [U,p]; positivity
  have hV : 0<V p := by
    dsimp [V,U,p]
    rw [add_zero,Real.log_div one_ne_zero hr.ne',Real.log_one]
    have H : γ/r<1-Real.log r := (div_lt_iff₀ hr).mpr (by simpa only [mul_comm] using hF)
    rw [mul_one_div]
    linarith only [H]
  have hUc : ContinuousAt U p := (continuous_fst.add continuous_snd).continuousAt
  have hLog : ContinuousAt (fun x=>Real.log (U x)) p :=
    (Real.continuousAt_log hU.ne').comp hUc
  have hVc : ContinuousAt V p := (continuousAt_const.add hLog).sub
    (continuousAt_const.mul continuous_fst.continuousAt)
  have H : ∀ᶠ x in 𝓝 p, 0<U x ∧ 0<V x :=
    (hUc.eventually (Ioi_mem_nhds hU)).and (hVc.eventually (Ioi_mem_nhds hV))
  obtain ⟨ρ,hρ,hBall⟩ := Metric.eventually_nhds_iff.mp H
  refine ⟨ρ,hρ,?_⟩
  intro w d hw hd
  refine hBall (y:=(w,d)) ?_
  rw [Prod.dist_eq,show p.1=1/r from rfl,show p.2=0 from rfl,Real.dist_eq,Real.dist_eq,sub_zero]
  exact max_lt hw hd

/-- Choose both fixed w-spreads with the same θ<1. The strict
manuscript placements are w_{-,1}>1/m_- and w_{+,2}<1/m_+.
The exact kernel exponent is positive at both upper u-endpoints. -/
theorem pratt_seed_two_spread_parameters (lo hi γ : ℝ)
    (hlo : 0<lo) (hhi : 0<hi)
    (hFlo : γ<lo*(1-Real.log lo)) (hFhi : γ<hi*(1-Real.log hi)) :
    ∃ θ w₁ w₂ v₁ v₂ : ℝ,
      0<θ ∧ θ<1 ∧ 1/lo<w₁ ∧ w₁<w₂ ∧ v₁<v₂ ∧ v₂<1/hi ∧
      0<w₁+Real.log θ ∧ 0<v₁+Real.log θ ∧
      0<1+Real.log (w₁+Real.log θ)-γ*w₁ ∧
      0<1+Real.log (v₁+Real.log θ)-γ*v₁ := by
  obtain ⟨ρ₁,hρ₁,hB₁⟩ := pratt_seed_spread_phase_neighborhood lo γ hlo hFlo
  obtain ⟨ρ₂,hρ₂,hB₂⟩ := pratt_seed_spread_phase_neighborhood hi γ hhi hFhi
  let d := min ρ₁ ρ₂/8
  have hd : 0<d := div_pos (lt_min hρ₁ hρ₂) (by norm_num)
  have hd1 : 8*d≤ρ₁ := by
    have H := min_le_left ρ₁ ρ₂
    dsimp [d]
    linarith only [H]
  have hd2 : 8*d≤ρ₂ := by
    have H := min_le_right ρ₁ ρ₂
    dsimp [d]
    linarith only [H]
  let θ := Real.exp (-d)
  let w₁ := 1/lo+d
  let w₂ := 1/lo+2*d
  let v₁ := 1/hi-2*d
  let v₂ := 1/hi-d
  have hw : |w₁-1/lo|<ρ₁ := by
    rw [show w₁-1/lo=d by dsimp [w₁]; ring,abs_of_pos hd]
    linarith only [hd,hd1]
  have hv : |v₁-1/hi|<ρ₂ := by
    rw [show v₁-1/hi=-(2*d) by dsimp [v₁]; ring,abs_neg,abs_of_pos (by positivity : 0<2*d)]
    linarith only [hd,hd2]
  have hlog : Real.log θ=-d := Real.log_exp _
  obtain ⟨hα₁,hβ₁⟩ := hB₁ w₁ (-d) hw
    (by rw [abs_neg,abs_of_pos hd]; linarith only [hd,hd1])
  obtain ⟨hα₂,hβ₂⟩ := hB₂ v₁ (-d) hv
    (by rw [abs_neg,abs_of_pos hd]; linarith only [hd,hd2])
  refine ⟨θ,w₁,w₂,v₁,v₂,Real.exp_pos _,Real.exp_lt_one_iff.mpr (by linarith),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp [w₁]; linarith only [hd]
  · dsimp [w₁,w₂]; linarith only [hd]
  · dsimp [v₁,v₂]; linarith only [hd]
  · dsimp [v₂]; linarith only [hd]
  · rwa [hlog]
  · rwa [hlog]
  · rwa [hlog]
  · rwa [hlog]

#print axioms pratt_seed_two_spread_parameters
end
end Pratt
