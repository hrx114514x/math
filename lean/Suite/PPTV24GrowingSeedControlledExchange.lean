import Suite.PPTV24GrowingSeedActualFold
import Suite.PPTV24GrowingSeedHalfTurnWith
namespace LeanSuite.PPTSlot
open scoped BigOperators Topology
open Filter
noncomputable section
variable {B : Type} [Fintype B] [DecidableEq B]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)

theorem seed_source_collision_actual_exchange_controlled
    (d s : B→ℂ) (hd : Function.Injective d) (i j : B) (ij : i≠j)
    (si : s i= -(d i+d j)) (sj : s j≠s i)
    (ok : ℂ→Prop) (ok0 : ∀ᶠ h in 𝓝 (0:ℂ), ok h) :
    ∃ h : ℝ→ℂ, Continuous h ∧ h 0=h 1 ∧ (∀ t,h t≠0 ∧ ok (h t)) ∧
      ∃ X Y : ℝ→E, Continuous X ∧ Continuous Y ∧
        X 1=Y 0 ∧ Y 1=X 0 ∧
        ∀ t : ℝ, X t≠Y t ∧ (X t).1=h t ∧ (Y t).1=h t ∧
          seedCollisionPivotMap d s (seedComplexOff d s) i 1 (X t)=((X t).2.2.1,0,0,0) ∧
          seedCollisionPivotMap d s (seedComplexOff d s) i 1 (Y t)=((Y t).2.2.1,0,0,0) := by
  let t₀ := -(d i+d j)
  let Δ := d j-d i
  let w := t₀-s j
  let f := seedCollisionPivotMap d s (seedComplexOff d s) i 1
  have Δ0 : Δ≠0 := sub_ne_zero.mpr (fun eq=>ij (hd eq).symm)
  have w0 : w≠0 := sub_ne_zero.mpr (fun eq=>sj (eq.symm.trans si.symm))
  obtain ⟨g,ga,g0,ge,u,ua,u0,he⟩ := seed_source_collision_actual_fold d s hd i j ij si sj
  obtain ⟨ε,ep,es⟩ := Metric.mem_nhds_iff.mp ga.eventually_analyticAt
  have c : ContinuousOn g (Metric.ball 0 ε) := fun v hv=>(es hv).continuousAt.continuousWithinAt
  let good (v : ℂ) := v∈Metric.ball 0 ε ∧ f (g v)=(t₀+v,0,0,0) ∧ (g v).1=v^2*u v ∧ ok (g v).1
  have good0 : ∀ᶠ v in 𝓝 (0:ℂ),good v := by
    have H : ∀ᶠ v in 𝓝 (0:ℂ), v∈Metric.ball 0 ε := Metric.ball_mem_nhds _ ep
    have t0 : Tendsto (fun v=>(g v).1) (𝓝 0) (𝓝 0) := by
      have H2 : Tendsto (fun v=>(g v).1) (𝓝 0) (𝓝 ((g 0).1)) := ga.continuousAt.fst
      rw [g0] at H2
      exact H2
    exact H.and (ge.and (he.and (t0.eventually ok0)))
  have ud := ua.hasStrictFDerivAt.hasStrictDerivAt
  obtain ⟨a,ap,U,V,uc,vc,uv,e0,e1⟩ := seed_complex_local_half_turn_exchange_with
    u _ (Δ/w) ud (div_ne_zero Δ0 w0) u0.symm good good0
  let h (t : ℝ) := ((a:ℂ)*Complex.exp (((Real.pi*t:ℝ):ℂ)*Complex.I))^2
  have hc : Continuous h := by unfold h; fun_prop
  have h01 : h 0=h 1 := by simp [h,Complex.exp_pi_mul_I]
  have hN (t : ℝ) : h t≠0 := by
    dsimp only [h]
    exact pow_ne_zero _ (mul_ne_zero (by exact_mod_cast ap.ne') (Complex.exp_ne_zero _))
  have ugood (t : ℝ) : good (U t) := (uv t).2.2.2.1
  have vgood (t : ℝ) : good (V t) := (uv t).2.2.2.2
  have Xu : Continuous (g∘U) :=
    continuous_iff_continuousOn_univ.mpr (c.comp uc.continuousOn (fun x _=>(ugood x).1))
  have Yu : Continuous (g∘V) :=
    continuous_iff_continuousOn_univ.mpr (c.comp vc.continuousOn (fun x _=>(vgood x).1))
  have HOK (t : ℝ) : ok (h t) := by
    have m : (g (U t)).1=h t := (ugood t).2.2.1.trans (uv t).1
    exact m ▸ (ugood t).2.2.2
  refine ⟨h,hc,h01,(fun t=>⟨hN t,HOK t⟩),g∘U,g∘V,Xu,Yu,congrArg g e0,congrArg g e1,?_⟩
  intro t
  have hU : (g (U t)).1=h t := (ugood t).2.2.1.trans (uv t).1
  have hV : (g (V t)).1=h t := (vgood t).2.2.1.trans (uv t).2.1
  have eu := (ugood t).2.1
  have ev := (vgood t).2.1
  have tu : (g (U t)).2.2.1=t₀+U t := congrArg Prod.fst eu
  have tv : (g (V t)).2.2.1=t₀+V t := congrArg Prod.fst ev
  refine ⟨?_,hU,hV,?_,?_⟩
  · intro A
    have ae := congrArg (fun p : E=>p.2.2.1) A
    change (g (U t)).2.2.1=(g (V t)).2.2.1 at ae
    rw [tu,tv] at ae
    exact (uv t).2.2.1 (add_left_cancel ae)
  · change f (g (U t))=((g (U t)).2.2.1,0,0,0)
    rw [eu,tu]
  · change f (g (V t))=((g (V t)).2.2.1,0,0,0)
    rw [ev,tv]

#print axioms seed_source_collision_actual_exchange_controlled
end
end LeanSuite.PPTSlot
