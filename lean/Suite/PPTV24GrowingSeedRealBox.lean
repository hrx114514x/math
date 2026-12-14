import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Complex.Basic
namespace LeanSuite.PPTSlot
open scoped Topology
open Filter
noncomputable section

theorem seed_complex_real_positive_zero_disk (f : ℂ→ℂ) (ε : ℝ) (ep : 0<ε)
    (ha : AnalyticOnNhd ℂ f (Metric.ball 0 ε))
    (zR : ∀ r : ℝ, 0<r → r<ε → f r=0) :
    ∀ z∈Metric.ball 0 ε,f z=0 := by
  have h0 : (0:ℂ)∈Metric.ball 0 ε := Metric.mem_ball_self ep
  have t0 : Tendsto (fun r : ℝ=>(r:ℂ)) (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h : Tendsto Complex.ofReal (𝓝 (0:ℝ)) (𝓝 ((0:ℝ):ℂ)) := Complex.ofRealCLM.continuous.continuousAt
      exact (by simpa using h.mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change (x:ℂ)≠0
      exact_mod_cast (show x≠0 from (show 0<x from hx).ne')
  have rsmall : ∀ᶠ r in 𝓝[>] (0:ℝ),r<ε :=
    (eventually_lt_nhds ep).filter_mono nhdsWithin_le_nhds
  have nf : ¬∀ᶠ z in 𝓝[≠] (0:ℂ), f z≠0 := by
    intro h
    have contradiction : ∀ᶠ r in 𝓝[>] (0:ℝ), False := by
      filter_upwards [t0.eventually h,self_mem_nhdsWithin,rsmall] with r hr rp rs
      exact hr (zR r rp rs)
    exact contradiction.exists.elim (fun _ h=>h)
  have e := (ha 0 h0).eventually_eq_zero_or_eventually_ne_zero.resolve_right nf
  exact ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball (0:ℂ) ε).isPreconnected h0 e

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "E" => (I→ℂ)
def seedComplexPolydisc (ε : ℝ) : Set E := {x | ∀ i, ‖x i‖<ε}

theorem seed_analytic_zero_on_positive_real_box (f : E→ℂ) (ε : ℝ) (ep : 0<ε)
    (ha : AnalyticOnNhd ℂ f (seedComplexPolydisc ε))
    (zr : ∀ x : E, x∈seedComplexPolydisc ε →
      (∀ i,∃ r : ℝ,0<r ∧ x i=r) → f x=0) :
    ∀ x∈seedComplexPolydisc ε,f x=0 := by
  have hc (S : Finset I) : ∀ x∈seedComplexPolydisc ε,
      (∀ i, i∉S → ∃ r : ℝ,0<r ∧ x i=r) → f x=0 := by
    induction S using Finset.induction_on with
    | empty =>
      intro x hx hr
      exact zr x hx (fun i=>hr i (Finset.not_mem_empty _))
    | insert i S hi ih =>
      intro x hx hr
      let g (z : ℂ) := f (Function.update x i z)
      let L : ℂ→L[ℂ]E := ContinuousLinearMap.pi
        (fun j=>if j=i then ContinuousLinearMap.id ℂ ℂ else (0:ℂ→L[ℂ]ℂ))
      have U (z : ℂ) : Function.update x i z=Function.update x i 0+L z := by
        funext j
        by_cases e : j=i
        · subst j; simp [L]
        · simp [L,e,Function.update_of_ne]
      have sub (z : ℂ) (hz : z∈Metric.ball 0 ε) : Function.update x i z∈seedComplexPolydisc ε := by
        intro j
        by_cases e : j=i
        · subst j; simpa [Metric.mem_ball,dist_zero_right] using hz
        · rw [Function.update_of_ne e]
          exact hx j
      have ga : AnalyticOnNhd ℂ g (Metric.ball 0 ε) := by
        intro z hz
        have Uc : AnalyticAt ℂ (Function.update x i) z := by
          have e : Function.update x i=(fun z=>Function.update x i 0+L z) := funext U
          rw [e]
          exact analyticAt_const.add (L.analyticAt z)
        have fa := ha _ (sub z hz)
        exact fa.comp Uc
      have gz (r : ℝ) (rp : 0<r) (rε : r<ε) : g r=0 := by
        apply ih _ (sub _ (by simpa [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]))
        intro j hj
        by_cases e : j=i
        · subst j; exact ⟨r,rp,by simp⟩
        · rw [Function.update_of_ne e]
          exact hr j (by simp [e,hj])
      have H := seed_complex_real_positive_zero_disk g ε ep ga gz (x i)
        (by simpa [Metric.mem_ball,dist_zero_right] using hx i)
      simpa [g,Function.update_eq_self] using H
  intro x hx
  exact hc Finset.univ x hx (by simp)

theorem seed_analytic_nonzero_germ_positive_real_point (f : E→ℂ) (ha : AnalyticAt ℂ f 0)
    (hn : ¬ f=ᶠ[𝓝 0]0) (ε : ℝ) (ep : 0<ε) :
    ∃ x∈seedComplexPolydisc ε, (∀ i,∃ r : ℝ,0<r ∧ x i=r) ∧ f x≠0 := by
  obtain ⟨r,rp,hr⟩ := Metric.mem_nhds_iff.mp ha.eventually_analyticAt
  let a := min r ε
  have ap : 0<a := lt_min rp ep
  have eq : seedComplexPolydisc a=Metric.ball (0:E) a := by
    ext x
    simp [seedComplexPolydisc,Metric.mem_ball,dist_zero_right,pi_norm_lt_iff ap]
  have ha' : AnalyticOnNhd ℂ f (seedComplexPolydisc a) := by
    intro x hx
    rw [eq] at hx
    exact hr (Metric.ball_subset_ball (min_le_left _ _) hx)
  by_contra! H
  have zR (x : E) (hx : x∈seedComplexPolydisc a)
      (hr : ∀ i,∃ r : ℝ,0<r ∧ x i=r) : f x=0 :=
    H x (fun i=>(hx i).trans_le (min_le_right _ _)) hr
  have hZ := seed_analytic_zero_on_positive_real_box f a ap ha' zR
  apply hn
  filter_upwards [Metric.ball_mem_nhds (0:E) ap] with x hx
  exact hZ x (eq ▸ hx)

#print axioms seed_analytic_nonzero_germ_positive_real_point
end
end LeanSuite.PPTSlot
