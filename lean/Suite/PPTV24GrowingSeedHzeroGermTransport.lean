import Suite.PPTV24GrowingSeedHzeroHolomorphicLift
import Suite.PPTV24GrowingSeedBranchOverlap
import Suite.PPTV24GrowingSeedGermTransport
namespace LeanSuite.PPTSlot
open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1600000
variable {B : Type} [Fintype B] [LinearOrder B]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)
local notation "P" => (B→ℂ) × ℂ

theorem seed_hzero_labeled_analytic_germ_transport
    (d : B→ℝ) (dp : ∀ k,0<d k) (hd : Function.Injective d) (i : B) (w : ℝ)
    (ok : (w:ℂ)∉seedHzeroBadSet d i) :
    ∃ γ : Path (d i:ℂ) (w:ℂ),
      let cp (t : unitInterval) : P := (seedHzeroMove d i (γ t),0)
      ∃ G : unitInterval→P→Sym2 B→E,
        (∀ t, AnalyticAt ℂ (G t) (cp t)) ∧
        (∀ t L,G t (cp t) L=seedHzeroLabeledLift d i L (γ t)) ∧
        (∀ t L,∀ᶠ x in 𝓝 (cp t), seedFullParameterChart (fun b=>(d b:ℂ)) (seedSymInf L)
          (x.1,G t x L)=(x.2,0,0,0)) ∧
        ∀ (D : (Sym2 B→E)→ℂ), (∀ z, AnalyticAt ℂ D z) → ∀ s t : unitInterval,
          (D ∘ G s =ᶠ[𝓝 (cp s)] 0) ↔ (D ∘ G t =ᶠ[𝓝 (cp t)] 0) := by
  obtain ⟨γ,γM,γC⟩ := seed_hzero_labeled_path d dp i w ok
  let cp (t : unitInterval) : P := (seedHzeroMove d i (γ t),0)
  let b (L : Sym2 B) (t : unitInterval) : E := seedHzeroLabeledLift d i L (γ t)
  let D (k : B) : ℂ := d k
  let rel (L : Sym2 B) (a : P) (e : E) :=
    seedFullParameterChart D (seedSymInf L) (a.1,e)=(a.2,0,0,0)
  have pc : Continuous cp := by
    apply Continuous.prodMk _ continuous_const
    apply continuous_pi
    intro k
    by_cases ki : k=i
    · subst k
      simpa [seedHzeroMove] using γ.continuous
    · simp only [seedHzeroMove,Function.update_of_ne ki]
      exact continuous_const
  have ex (L : Sym2 B) (t : unitInterval) :=
    seed_hzero_labeled_full_holomorphic_lift d dp hd i L (γ t) (γM t)
  choose G ga g0 gr gl using ex
  have gA (L : Sym2 B) (t : unitInterval) : AnalyticAt ℂ (G L t) (cp t) := ga L t
  have gL (L : Sym2 B) (t : unitInterval) : ∀ᶠ a : P×E in 𝓝 (cp t,b L t),
      rel L a.1 a.2 → G L t a.1=a.2 := by
    let j (x : P × E) : (B→ℂ) × E := (x.1.1,x.2)
    have jc : Continuous j := (continuous_fst.comp continuous_fst).prodMk continuous_snd
    have jT : Tendsto j (𝓝 (cp t,b L t))
        (𝓝 (seedHzeroMove d i (γ t),b L t)) := jc.continuousAt
    filter_upwards [jT.eventually (gl L t)] with a e ha
    have h0 : a.2.1=a.1.2 := congrArg Prod.fst ha
    have q : seedFullParameterChart D (seedSymInf L) (j a)=(a.2.1,0,0,0) := by
      rw [h0]
      exact ha
    have e' : G L t (a.1.1,a.2.1)=a.2 := e q
    rwa [h0] at e'
  have r0 (L : Sym2 B) (t : unitInterval) : rel L (cp t) (b L t) := by
    have H := seed_hzero_labeled_lift_regular d dp i L (γ t) (γM t)
    have ee : (seedCollisionPivotMap D (cp t).1 (seedComplexOff D (cp t).1) (seedSymInf L) 1 (b L t)).2=0 :=
      congrArg Prod.snd H.2.2
    exact Prod.ext H.2.1 ee
  have lr (L : Sym2 B) (t : unitInterval) : ∀ᶠ q in 𝓝 (cp t),rel L q (G L t q) := gr L t
  have ln (L : Sym2 B) (t : unitInterval) : G L t (cp t)=b L t := g0 L t
  let T (t : unitInterval) (a : P) (L : Sym2 B) := G L t a
  have TA (t : unitInterval) : AnalyticAt ℂ (T t) (cp t) :=
    analyticAt_pi_iff.mpr (fun L=>gA L t)
  have ov (t : unitInterval) : ∀ᶠ s in 𝓝 t, T s =ᶠ[𝓝 (cp s)] T t := by
    have EL : ∀ L, ∀ᶠ s in 𝓝 t, G L s =ᶠ[𝓝 (cp s)] G L t := fun L=>
      seed_unique_local_branches_overlap cp (b L) pc (γC L) (rel L) (r0 L) (G L) (ln L)
        (fun k=>(gA L k).continuousAt) (lr L) (gL L) t
    filter_upwards [eventually_all.mpr EL] with s hs
    have all : ∀ᶠ q in 𝓝 (cp s), ∀ L, G L s q=G L t q := eventually_all.mpr hs
    exact all.mono (fun q e=>funext e)
  refine ⟨γ,T,TA,fun t L=>ln L t,fun t L=>lr L t,?_⟩
  intro poly pa s t
  exact seed_analytic_zero_germ_transport cp (fun t=>poly∘T t) pc
    (fun t=>(pa (T t (cp t))).comp (TA t))
    (fun t=>(ov t).mono (fun s h=>h.mono (fun x e=>congrArg poly e))) s t

#print axioms seed_hzero_labeled_analytic_germ_transport
end
end LeanSuite.PPTSlot
