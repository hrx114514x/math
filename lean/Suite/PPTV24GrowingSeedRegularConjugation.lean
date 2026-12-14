import Suite.PPTV24GrowingSeedFullParameterChart
import Suite.PPTV24GrowingSeedConjugation
namespace LeanSuite.PPTSlot
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 800000
variable {B : Type} [Fintype B] [DecidableEq B]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)
local notation "P" => (B→ℂ) × ℂ

theorem seed_full_parameter_chart_star (d : B→ℂ) (rd : star d=d) (i : B) (s : B→ℂ) (p : E) :
    seedFullParameterChart d i (star s,star p)=star (seedFullParameterChart d i (s,p)) := by
  have H := seed_pivot_chart_star d s i p
  rw [rd] at H
  have h : (seedCollisionPivotMap d (star s) (seedComplexOff d (star s)) i 1 (star p)).2=
      (star (seedCollisionPivotMap d s (seedComplexOff d s) i 1 p)).2 := congrArg Prod.snd H
  exact Prod.ext rfl h

theorem seed_regular_real_parameter_lift (d s : B→ℂ) (rd : star d=d) (i : B)
    (p : E) (rp : star p=p) (G : P→E)
    (gA : AnalyticAt ℂ G (s,p.1)) (g0 : G (s,p.1)=p)
    (gR : ∀ᶠ y in 𝓝 (s,p.1),seedFullParameterChart d i (y.1,G y)=(y.2,0,0,0))
    (gL : ∀ᶠ x in 𝓝 (s,p), seedFullParameterChart d i x=(x.2.1,0,0,0) →
      G (x.1,x.2.1)=x.2) :
    ∀ᶠ y : P in 𝓝 (s,p.1), star y=y → star (G y)=G y := by
  let k (y : P) := (y.1,star (G y))
  have kC : ContinuousAt k (s,p.1) :=
    continuous_fst.continuousAt.prodMk (continuous_star.continuousAt.comp gA.continuousAt)
  have k0 : k (s,p.1)=(s,p) := Prod.ext rfl ((congrArg star g0).trans rp)
  have kT : Tendsto k (𝓝 (s,p.1)) (𝓝 (s,p)) := by rw [←k0]; exact kC
  filter_upwards [kT.eventually gL,gR] with y eu er re
  have ys : star y.1=y.1 := congrArg Prod.fst re
  have yh : star y.2=y.2 := congrArg Prod.snd re
  have h : (G y).1=y.2 := congrArg Prod.fst er
  have w := seed_full_parameter_chart_star d rd i y.1 (G y)
  rw [ys,er] at w
  have e : seedFullParameterChart d i (k y)=((k y).2.1,0,0,0) := by
    change seedFullParameterChart d i (y.1,star (G y))=(star (G y).1,0,0,0)
    rw [w,h]
    simp [Prod.star_def]
  have a := eu e
  change G (y.1,star (G y).1)=star (G y) at a
  rw [h,yh] at a
  exact a.symm

#print axioms seed_full_parameter_chart_star
#print axioms seed_regular_real_parameter_lift
end
end LeanSuite.PPTSlot
