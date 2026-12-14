import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Connected.Clopen
namespace LeanSuite.PPTSlot
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000
variable {X E : Type} [TopologicalSpace X] [PreconnectedSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem seed_analytic_zero_germ_transport (p : X→E) (f : X→E→ℂ)
    (pc : Continuous p) (fa : ∀ x, AnalyticAt ℂ (f x) (p x))
    (overlap : ∀ x, ∀ᶠ y in 𝓝 x, f y =ᶠ[𝓝 (p y)] f x) (x y : X) :
    (f x =ᶠ[𝓝 (p x)] 0) ↔ (f y =ᶠ[𝓝 (p y)] 0) := by
  let Z : Set X := {x | f x =ᶠ[𝓝 (p x)] 0}
  have locally (a : X) : ∀ᶠ b in 𝓝 a, (b∈Z ↔ a∈Z) := by
    obtain ⟨r,rp,rr⟩ := Metric.mem_nhds_iff.mp (fa a).eventually_analyticAt
    let B := Metric.ball (p a) r
    have bb : B∈𝓝 (p a) := Metric.ball_mem_nhds _ rp
    have ba : p a∈B := Metric.mem_ball_self rp
    have aB : AnalyticOnNhd ℂ (f a) B := fun x hx=>rr hx
    have con : IsPreconnected B := (convex_ball (p a) r).isPreconnected
    have pb : ∀ᶠ b in 𝓝 a,p b∈B := pc.continuousAt.eventually bb
    filter_upwards [overlap a,pb] with b eq mb
    have C : ∀ z∈B, (f a =ᶠ[𝓝 z] 0) → EqOn (f a) 0 B := by
      intro z hz zz
      exact aB.eqOn_of_preconnected_of_eventuallyEq (fun _ _=>analyticAt_const) con hz zz
    have from_eq (z : E) (hz : z∈B) (e : EqOn (f a) 0 B) :
        f a =ᶠ[𝓝 z] 0 := by
      have eb : ∀ᶠ q in 𝓝 z,q∈B := Metric.isOpen_ball.mem_nhds hz
      exact eb.mono (fun t ht=>e ht)
    constructor
    · intro h
      exact from_eq _ ba (C _ mb (eq.symm.trans h))
    · intro h
      exact eq.trans (from_eq _ mb (C _ ba h))
  have op : IsOpen Z := by
    rw [isOpen_iff_mem_nhds]
    intro a ha
    exact (locally a).mono (fun b hb=>hb.mpr ha)
  have cop : IsOpen Zᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro a ha
    exact (locally a).mono (fun b hb e=>ha (hb.mp e))
  have cl : IsClopen Z := ⟨isOpen_compl_iff.mp cop,op⟩
  constructor
  · intro h
    have all := cl.eq_univ ⟨x,h⟩
    change y∈Z
    rw [all]; exact Set.mem_univ y
  · intro h
    have all := cl.eq_univ ⟨y,h⟩
    change x∈Z
    rw [all]; exact Set.mem_univ x
#print axioms seed_analytic_zero_germ_transport
end
end LeanSuite.PPTSlot
