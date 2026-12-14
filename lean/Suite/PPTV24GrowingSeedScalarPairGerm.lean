import Suite.PPTV24GrowingSeedAllRatesCollision
import Suite.PPTV24GrowingSeedCollisionHRegularInverse
import Suite.PPTV24GrowingSeedTwoParameterChart
namespace LeanSuite.PPTSlot
open Filter Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 1400000
variable {B : Type} [Fintype B] [DecidableEq B]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)
local notation "P" => (B→ℂ) × ℂ

def seedHRegularAt (d : B→ℂ) (i : B) (s : B→ℂ) (p : E) : Prop :=
  ∃ J : P→E, AnalyticAt ℂ J (s,p.1) ∧ J (s,p.1)=p ∧
    (∀ᶠ x in 𝓝 (s,p.1), seedFullParameterChart d i (x.1,J x)=(x.2,0,0,0)) ∧
    (∀ᶠ x in 𝓝 (s,p), seedFullParameterChart d i x=(x.2.1,0,0,0) →
      J (x.1,x.2.1)=x.2)

theorem seed_source_scalar_chart_regular_at_derivative
    (d s : B→ℂ) (hd : Function.Injective d) (i j : B) (ij : i≠j)
    (si : s i= -(d i+d j)) (sj : s j≠s i)
    (g : ℂ × ℂ→E) (ga : AnalyticAt ℂ g 0)
    (g0 : g 0=(0,d i*d j,-(d i+d j),Pi.single i 1))
    (gr : ∀ᶠ x in 𝓝 (0:ℂ × ℂ), seedCollisionPivotMap d (seedMoveCoordinate s i x.1)
        (seedComplexOff d (seedMoveCoordinate s i x.1)) i 1 (g x)=(-(d i+d j)+x.2,0,0,0)) :
    ∀ᶠ x : ℂ × ℂ in 𝓝 0, deriv (fun v : ℂ => (g (x.1,v)).1) x.2 ≠ 0 →
      seedHRegularAt d i (seedMoveCoordinate s i x.1) (g x) := by
  let t₀ := -(d i+d j)
  let p : E := (0,d i*d j,t₀,Pi.single i 1)
  obtain ⟨G,hA,h0,hR,hL⟩ := seed_source_collision_all_rates_local_t_chart d s hd i j ij si sj
  let w (x : ℂ × ℂ) := seedMoveCoordinate s i x.1
  let n (x : ℂ × ℂ) : P := (w x,t₀+x.2)
  let m (x : ℂ × ℂ) : (B→ℂ) × E := (w x,g x)
  have wC : Continuous w := by unfold w seedMoveCoordinate; fun_prop
  have w0 : w 0=s := by simp [w,seedMoveCoordinate]
  have nC : Continuous n := wC.prodMk (continuous_const.add continuous_snd)
  have n0 : n 0=(s,t₀) := Prod.ext w0 (add_zero t₀)
  have mC : ContinuousAt m (0:ℂ × ℂ) := wC.continuousAt.prodMk ga.continuousAt
  have m0 : m 0=(s,p) := Prod.ext w0 g0
  have nT : Tendsto n (𝓝 0) (𝓝 (s,t₀)) := by rw [←n0]; exact nC.continuousAt
  have mT : Tendsto m (𝓝 0) (𝓝 (s,p)) := by rw [←m0]; exact mC
  obtain ⟨U,US,uo,um⟩ := mem_nhds_iff.mp hR
  obtain ⟨V,VS,vo,vm⟩ := mem_nhds_iff.mp hL
  have glue : g =ᶠ[𝓝 (0:ℂ × ℂ)] G∘n := by
    filter_upwards [gr,mT.eventually hL] with x e r
    have T : (g x).2.2.1=t₀+x.2 := congrArg Prod.fst e
    have tM : seedFullCollisionChart d i (m x)=((g x).2.2.1,0,0,0) := by
      rw [T]
      exact e
    have aa := r tM
    change G (w x,(g x).2.2.1)=g x at aa
    rw [T] at aa
    exact aa.symm
  obtain ⟨W,WS,wo,wm⟩ := mem_nhds_iff.mp glue
  filter_upwards [nT.eventually hA.eventually_analyticAt,nT.eventually (uo.mem_nhds um),
    mT.eventually (vo.mem_nhds vm),wo.mem_nhds wm] with x AX UX VX WX nz
  have eq0 : g x=G (n x) := WS WX
  have TX : ∀ᶠ y in 𝓝 (n x), seedFullCollisionChart d i (y.1,G y)=(y.2,0,0,0) :=
    (show ∀ᶠ y in 𝓝 (n x),y∈U from uo.mem_nhds UX).mono (fun _ hy=>US hy)
  have TL : ∀ᶠ y in 𝓝 (w x,G (n x)),seedFullCollisionChart d i y=(y.2.2.2.1,0,0,0) →
      G (y.1,y.2.2.2.1)=y.2 := by
    rw [←eq0]
    exact (show ∀ᶠ y in 𝓝 (m x),y∈V from vo.mem_nhds VX).mono (fun _ hy=>VS hy)
  let k (v : ℂ) : ℂ × ℂ := (x.1,v)
  have kc : Continuous k := continuous_const.prodMk continuous_id
  have k0 : k x.2=x := Prod.ext rfl rfl
  have kt : Tendsto k (𝓝 x.2) (𝓝 x) := by rw [←k0]; exact kc.continuousAt
  have dz : (fun v : ℂ=>(g (x.1,v)).1) =ᶠ[𝓝 x.2]
      (fun v : ℂ=>(G (w x,t₀+v)).1) := by
    have ev : ∀ᶠ y in 𝓝 x, g y=G (n y) := (show ∀ᶠ y in 𝓝 x,y∈W from wo.mem_nhds WX).mono
      (fun _ r=>WS r)
    exact (kt.eventually ev).mono (fun v e=>congrArg Prod.fst (show g (x.1,v)=G (w x,t₀+v) from e))
  let H (v : ℂ) := (G (w x,v)).1
  let shift (v : ℂ) := t₀+v
  have As : AnalyticAt ℂ (fun v : ℂ => (w x,v)) (t₀+x.2) := analyticAt_const.prod analyticAt_id
  have AF : AnalyticAt ℂ (G∘fun v : ℂ => (w x,v)) (t₀+x.2) :=
    AnalyticAt.comp (f:=fun v : ℂ => (w x,v)) (g:=G) AX As
  let pol := ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ × (B→ℂ))
  have HA : AnalyticAt ℂ H (shift x.2) :=
    AnalyticAt.comp (f:=G∘fun v : ℂ => (w x,v)) (g:=pol) (pol.analyticAt _) AF
  have Hd : HasDerivAt H (deriv H (shift x.2)) (shift x.2) := HA.differentiableAt.hasDerivAt
  have Sd : HasDerivAt shift (1:ℂ) x.2 := (hasDerivAt_id x.2).const_add t₀
  have eqd : deriv (H∘shift) x.2=deriv H (shift x.2) := by
    simpa only [mul_one] using (Hd.comp x.2 Sd).deriv
  have nk : deriv H (shift x.2)≠0 := by
    have E0 : deriv (fun v=>(g (x.1,v)).1) x.2=deriv (H∘shift) x.2 := dz.deriv_eq
    rwa [←eqd,←E0]
  rw [eq0]
  exact seed_full_collision_t_to_h_chart d i G (w x) (t₀+x.2) AX TX TL nk

#print axioms seed_source_scalar_chart_regular_at_derivative
end
end LeanSuite.PPTSlot
