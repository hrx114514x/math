import Suite.PPTV24GrowingSeedPivotRenormalize
import Suite.PPTV24GrowingSeedScalarPairGerm
namespace LeanSuite.PPTSlot
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1400000
variable {B : Type} [Fintype B] [DecidableEq B]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)
local notation "P" => (B→ℂ) × ℂ

theorem seed_pivot_renormalize_analytic (j : B) (x : E) (nz : x.2.2.2 j≠0) :
    AnalyticAt ℂ (seedPivotRenormalize j) x := by
  let h := ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ × (B→ℂ))
  let z := (ContinuousLinearMap.fst ℂ ℂ (ℂ × (B→ℂ))).comp
    (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ × (B→ℂ)))
  let zz := (ContinuousLinearMap.snd ℂ ℂ (ℂ × (B→ℂ))).comp
    (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ × (B→ℂ)))
  let t := (ContinuousLinearMap.fst ℂ ℂ (B→ℂ)).comp zz
  let y := (ContinuousLinearMap.snd ℂ ℂ (B→ℂ)).comp zz
  let c := (ContinuousLinearMap.proj j).comp y
  exact (h.analyticAt _).prod ((z.analyticAt _).prod ((t.analyticAt _).prod
    (((c.analyticAt _).inv nz).smul (y.analyticAt _))))

theorem seed_full_parameter_chart_pivot_one (d : B→ℂ) (s : B→ℂ) (i : B) (h : ℂ) (p : E)
    (e : seedFullParameterChart d i (s,p)=(h,0,0,0)) :
    p.2.2.2 i=1 :=
  sub_eq_zero.mp (congrArg (fun z : E=>z.2.1) e)

theorem seed_pivot_change_regular_germ (d s : B→ℂ) (i j : B) (p : E)
    (reg : seedHRegularAt d i s p) (j0 : p.2.2.2 j≠0) :
    seedHRegularAt d j s (seedPivotRenormalize j p) := by
  obtain ⟨G,ga,g0,gr,gl⟩ := reg
  let NJ := seedPivotRenormalize j
  let NI := seedPivotRenormalize i
  have h0 : p.2.2.2 i=1 := by
    have h : (s,p.1)∈{a : P | seedFullParameterChart d i (a.1,G a)=(a.2,0,0,0)} := mem_of_mem_nhds gr
    change seedFullParameterChart d i (s,G (s,p.1))=(p.1,0,0,0) at h
    rw [g0] at h
    exact seed_full_parameter_chart_pivot_one d s i p.1 p h
  have rA : AnalyticAt ℂ NJ (G (s,p.1)) := by rw [g0]; exact seed_pivot_renormalize_analytic j p j0
  have nr : ∀ᶠ a in 𝓝 (s,p.1), (G a).2.2.2 j≠0 := by
    have c : ContinuousAt (fun a : P =>(G a).2.2.2 j) (s,p.1) :=
      (continuous_apply j).continuousAt.comp ga.continuousAt.snd.snd.snd
    have nz : (G (s,p.1)).2.2.2 j≠0 := by rw [g0]; exact j0
    exact c.eventually_ne nz
  refine ⟨NJ∘G,rA.comp ga,congrArg NJ g0,?_,?_⟩
  · filter_upwards [gr,nr] with a e en
    exact seed_pivot_renormalize_chart d a.1 i j (G a) a.2 e en
  · let k (x : (B→ℂ) × E) := (x.1,NI x.2)
    have ni0 : (NJ p).2.2.2 i≠0 := by
      change (p.2.2.2 j)⁻¹*p.2.2.2 i≠0
      rw [h0,mul_one]
      exact inv_ne_zero j0
    have kc : ContinuousAt k (s,NJ p) :=
      continuous_fst.continuousAt.prodMk (ContinuousAt.comp (f:=fun x : (B→ℂ) × E => x.2) (g:=NI)
        (seed_pivot_renormalize_analytic i (NJ p) ni0).continuousAt continuous_snd.continuousAt)
    have k0 : k (s,NJ p)=(s,p) := Prod.ext rfl (seed_pivot_renormalize_back i j p h0 j0)
    have kt : Tendsto k (𝓝 (s,NJ p)) (𝓝 (s,p)) := by rw [←k0]; exact kc
    have nz : ∀ᶠ x : (B→ℂ) × E in 𝓝 (s,NJ p),x.2.2.2.2 i≠0 :=
      ((continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))).continuousAt.eventually_ne ni0
    filter_upwards [kt.eventually gl,nz] with x left x0 e
    have y1 : x.2.2.2.2 j=1 := seed_full_parameter_chart_pivot_one d x.1 j x.2.1 x.2 e
    have e' := seed_pivot_renormalize_chart d x.1 j i x.2 x.2.1 e x0
    have iq : seedFullParameterChart d i (k x)=((k x).2.1,0,0,0) := e'
    have X : G (x.1,x.2.1)=NI x.2 := left iq
    change NJ (G (x.1,x.2.1))=x.2
    rw [X]
    exact seed_pivot_renormalize_back j i x.2 y1 x0

#print axioms seed_pivot_renormalize_analytic
#print axioms seed_pivot_change_regular_germ
end
end LeanSuite.PPTSlot
