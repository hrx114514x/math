import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Complex.Basic
namespace LeanSuite.PPTSlot
open scoped Topology BigOperators
open Filter
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]

theorem seed_analytic_germ_mul_nonzero {f g : E→ℂ} {x : E}
    (fa : AnalyticAt ℂ f x) (ga : AnalyticAt ℂ g x)
    (fn : ¬ f=ᶠ[𝓝 x]0) (gn : ¬g=ᶠ[𝓝 x]0) :
    ¬(f*g)=ᶠ[𝓝 x]0 := by
  intro e
  have N := e.and (fa.eventually_analyticAt.and ga.eventually_analyticAt)
  obtain ⟨r,r0,hr⟩ := Metric.mem_nhds_iff.mp N
  have ex : ∃ y ∈ Metric.ball x r, f y≠0 := by
    by_contra! he
    apply fn
    filter_upwards [Metric.ball_mem_nhds x r0] with y hy
    exact he y hy
  obtain ⟨y,yB,fy⟩ := ex
  have ff : ContinuousAt f y := (hr yB).2.1.continuousAt
  have eG : g=ᶠ[𝓝 y]0 := by
    filter_upwards [ff.eventually_ne fy, Metric.isOpen_ball.mem_nhds yB] with z fz zB
    have hz : f z*g z=0 := (hr zB).1
    exact (mul_eq_zero.mp hz).resolve_left fz
  have gh : AnalyticOnNhd ℂ g (Metric.ball x r) := fun _ hz=>(hr hz).2.2
  have hg := gh.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball x r).isPreconnected yB eG
  apply gn
  filter_upwards [Metric.ball_mem_nhds x r0] with z hz
  exact hg hz

theorem seed_analytic_finite_germs_product_nonzero {I : Type} (S : Finset I) (f : I→E→ℂ)
    (x : E) (ha : ∀ i∈S,AnalyticAt ℂ (f i) x) (hn : ∀ i∈S,¬f i=ᶠ[𝓝 x]0) :
    ¬(fun z=>∏ i∈S,f i z)=ᶠ[𝓝 x]0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro e
    have n := e.self_of_nhds
    simpa using n
  | insert i T hi ih =>
    have hA : AnalyticAt ℂ (fun z=>∏ j∈T,f j z) x :=
      T.analyticAt_prod (fun j hj=>ha j (Finset.mem_insert_of_mem hj))
    have hN := ih (fun j hj=>ha j (Finset.mem_insert_of_mem hj)) (fun j hj=>hn j (Finset.mem_insert_of_mem hj))
    have H := seed_analytic_germ_mul_nonzero (ha i (Finset.mem_insert_self _ _)) hA
      (hn i (Finset.mem_insert_self _ _)) hN
    simpa only [Finset.prod_insert hi] using H

#print axioms seed_analytic_finite_germs_product_nonzero
end
end LeanSuite.PPTSlot
