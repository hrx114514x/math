import Suite.PPTV24GrowingSeedAllRatesCollision
import Suite.PPTV24GrowingSeedParametricAnalyticInverse
namespace LeanSuite.PPTSlot
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000
variable {B : Type} [Fintype B] [DecidableEq B]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)
local notation "P" => (B→ℂ) × ℂ

theorem seed_full_collision_t_to_h_chart (d : B→ℂ) (i : B) (G : P→E)
    (s : B→ℂ) (z : ℂ) (ga : AnalyticAt ℂ G (s,z))
    (tr : ∀ᶠ x in 𝓝 (s,z), seedFullCollisionChart d i (x.1,G x)=(x.2,0,0,0))
    (tl : ∀ᶠ x in 𝓝 (s,G (s,z)), seedFullCollisionChart d i x=(x.2.2.2.1,0,0,0) →
      G (x.1,x.2.2.2.1)=x.2)
    (reg : deriv (fun v : ℂ=>(G (s,v)).1) z≠0) :
    let p := G (s,z)
    let h := p.1
    ∃ J : P→E, AnalyticAt ℂ J (s,h) ∧ J (s,h)=p ∧
      (∀ᶠ x in 𝓝 (s,h), seedFullParameterChart d i (x.1,J x)=(x.2,0,0,0)) ∧
      (∀ᶠ x in 𝓝 (s,p), seedFullParameterChart d i x=(x.2.1,0,0,0) →
        J (x.1,x.2.1)=x.2) := by
  dsimp only
  let p := G (s,z)
  let H (x : P) := (G x).1
  let h := p.1
  let π := ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ × (B→ℂ))
  have HA : AnalyticAt ℂ H (s,z) :=
    AnalyticAt.comp (f:=G) (g:=π) (π.analyticAt _) ga
  let k (v : ℂ) : P := (s,v)
  have ka : AnalyticAt ℂ k z := analyticAt_const.prod analyticAt_id
  have hA : AnalyticAt ℂ (H∘k) z := HA.comp ka
  let D : ℂ→L[ℂ]ℂ := (ContinuousLinearMap.id ℂ ℂ).smulRight (deriv (H∘k) z)
  have HD : HasStrictFDerivAt (H∘k) D z := hA.hasStrictFDerivAt.hasStrictDerivAt.hasStrictFDerivAt
  have dI : Function.Injective D := by
    intro a b e
    change a * deriv (H∘k) z = b * deriv (H∘k) z at e
    exact mul_right_cancel₀ reg e
  obtain ⟨V,vA,v0,vR,vL⟩ := seed_full_parameter_analytic_inverse H s z HA D HD dI
  let J₀ (x : P) : P := (x.1,V x)
  have jA : AnalyticAt ℂ J₀ (s,h) :=
    ((ContinuousLinearMap.fst ℂ (B→ℂ) ℂ).analyticAt _).prod vA
  have j0 : J₀ (s,h)=(s,z) := Prod.ext rfl v0
  have jt : Tendsto J₀ (𝓝 (s,h)) (𝓝 (s,z)) := by rw [←j0]; exact jA.continuousAt
  refine ⟨G∘J₀,(show AnalyticAt ℂ G (J₀ (s,h)) by rw [j0]; exact ga).comp jA,?_,?_,?_⟩
  · change G (J₀ (s,h))=p
    rw [j0]
  · filter_upwards [vR,jt.eventually tr] with x e τ
    have T' : (seedFullCollisionChart d i ((J₀ x).1,G (J₀ x))).2=0 := congrArg Prod.snd τ
    exact Prod.ext e T'
  · let j (x : (B→ℂ)×E) : P := (x.1,x.2.2.2.1)
    have jC : Continuous j :=
      continuous_fst.prodMk (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
    have jz : j (s,p)=(s,z) := by
      have es := mem_of_mem_nhds tr
      exact Prod.ext rfl (congrArg Prod.fst es)
    have T : Tendsto j (𝓝 (s,p)) (𝓝 (s,z)) := by rw [←jz]; exact jC.continuousAt
    filter_upwards [tl,T.eventually vL] with x a b e
    have ee : (seedFullParameterChart d i x).2=0 := congrArg Prod.snd e
    have e' : seedFullCollisionChart d i x=(x.2.2.2.1,0,0,0) := Prod.ext rfl ee
    have g : G (j x)=x.2 := a e'
    have lh : H (j x)=x.2.1 := congrArg Prod.fst g
    have vv : V (x.1,H (j x))=x.2.2.2.1 := b
    rw [lh] at vv
    change G (x.1,V (x.1,x.2.1))=x.2
    rw [vv]
    exact g

#print axioms seed_full_collision_t_to_h_chart
end
end LeanSuite.PPTSlot
