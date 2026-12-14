import Suite.PPTV24GrowingSeedFullParameterChart
import Suite.PPTV24GrowingSeedParametricAnalyticInverse
namespace LeanSuite.PPTSlot
open Filter
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 1600000
variable {B : Type} [Fintype B] [LinearOrder B]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)
local notation "P" => (B→ℂ)

theorem seed_hzero_labeled_full_holomorphic_lift (d : B→ℝ) (dp : ∀ k,0<d k)
    (hd : Function.Injective d) (i : B) (Q : Sym2 B) (w : ℂ)
    (ok : w∉seedHzeroBadSet d i) :
    let k := seedSymInf Q
    let q := seedHzeroMove d i w
    let D : B→ℂ := fun b=>d b
    let p := seedHzeroLabeledLift d i Q w
    ∃ G : (P × ℂ)→E, AnalyticAt ℂ G (q,0) ∧ G (q,0)=p ∧
      (∀ᶠ x in 𝓝 (q,0), seedFullParameterChart D k (x.1,G x)=(x.2,0,0,0)) ∧
      (∀ᶠ r in 𝓝 (q,p), seedFullParameterChart D k r=(r.2.1,0,0,0) →
        G (r.1,r.2.1)=r.2) := by
  dsimp only
  let k := seedSymInf Q
  let q := seedHzeroMove d i w
  let D : B→ℂ := fun b=>d b
  let p := seedHzeroLabeledLift d i Q w
  let F := seedFullParameterChart D k
  have p0 : F (q,p)=0 := by
    have pr := seed_hzero_labeled_lift_regular d dp i Q w ok
    have e : seedCollisionPivotMap D q (seedComplexOff D q) k 1 p=(p.2.2.1,0,0,0) := pr.2.2
    have ee : (seedCollisionPivotMap D q (seedComplexOff D q) k 1 p).2=0 := congrArg Prod.snd e
    exact Prod.ext pr.2.1 ee
  obtain ⟨A,Ad,Ae⟩ := seedCollisionPivotMap_strict_derivative
    D q (seedComplexOff D q) k 1 p.2.1 p.2.2.1 p.2.2.2
  have Ad' : HasStrictFDerivAt (seedCollisionPivotMap D q (seedComplexOff D q) k 1) A p := by
    have pz : p.1=0 := (seed_hzero_labeled_lift_regular d dp i Q w ok).2.1
    rwa [show p=(0,p.2.1,p.2.2.1,p.2.2.2) from Prod.ext pz rfl]
  let hL := ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ × (B→ℂ))
  let sL := ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ × (B→ℂ))
  let A' := hL.prod (sL.comp A)
  have fd : HasStrictFDerivAt (fun b=>F (q,b)) A' p :=
    (hL.hasStrictFDerivAt (x:=p)).prodMk (sL.hasStrictFDerivAt.comp p Ad')
  have di : Function.Injective A' := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro b e
    have hh : b.1=0 := congrArg Prod.fst e
    have eo : (A b).2=0 := congrArg Prod.snd e
    rw [Ae] at eo
    have yi : b.2.2.2 k=0 := congrArg Prod.fst eo
    have bot : growingSeed_linearBottom q p.2.2.1 p.2.2.2 b.2.2.1 b.2.2.2=0 :=
      congrArg (fun z : ℂ × ℂ × (B→ℂ)=>z.2.1) eo
    have tp : ∀ j,growingSeed_linearTop D p.2.1 p.2.2.1 p.2.2.2 b.2.1 b.2.2.1 b.2.2.2 j=0 := by
      intro j
      have z := congrArg (fun y : ℂ × ℂ × (B→ℂ)=>y.2.2 j) eo
      change _ + b.1*(∑ l,seedComplexOff D q j l*p.2.2.2 l)=0 at z
      simpa [hh,growingSeed_linearTop] using z
    obtain ⟨a,b',c⟩ := seed_hzero_labeled_lift_linear_kernel_zero d dp hd i Q w ok
      b.2.1 b.2.2.1 b.2.2.2 yi tp bot
    exact Prod.ext hh (Prod.ext a (Prod.ext b' c))
  obtain ⟨J,jc,j0,jr,jl⟩ :=
    seed_full_parameter_analytic_inverse F q p (seed_full_parameter_chart_analytic D k (q,p)) A' fd di
  let n (x : P × ℂ) : P × E := (x.1,x.2,0,0,0)
  have na : AnalyticAt ℂ n (q,0) :=
    ((ContinuousLinearMap.fst ℂ P ℂ).analyticAt _).prod
      (((ContinuousLinearMap.snd ℂ P ℂ).analyticAt _).prod analyticAt_const)
  have n0 : n (q,0)=(q,F (q,p)) := by rw [p0]; rfl
  have nt : Tendsto n (𝓝 (q,0)) (𝓝 (q,F (q,p))) := by rw [←n0]; exact na.continuousAt
  refine ⟨J∘n,(show AnalyticAt ℂ J (n (q,0)) by rw [n0]; exact jc).comp na,?_,?_,?_⟩
  · change J (n (q,0))=p
    rwa [n0]
  · exact nt.eventually jr
  · filter_upwards [jl] with r e h
    change J (n (r.1,r.2.1))=r.2
    change F r=(r.2.1,0,0,0) at h
    rw [show n (r.1,r.2.1)=(r.1,F r) by rw [h]]
    exact e

#print axioms seed_hzero_labeled_full_holomorphic_lift
end
end LeanSuite.PPTSlot
