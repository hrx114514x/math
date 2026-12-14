import Suite.PPTV24GrowingSeedNonzeroGerms
import Suite.PPTV24GrowingSeedRealBox
namespace LeanSuite.PPTSlot
open Filter Set
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 1300000
variable {B J : Type} [Fintype B] [Fintype J]
local notation "P" => (B→ℂ) × ℂ
local notation "E" => (Option B→ℂ)

theorem seed_positive_parameter_point_avoids_finitely_many_germs
    (d : B→ℝ) (f : J→P→ℂ)
    (fa : ∀ j,AnalyticAt ℂ (f j) ((fun b=>(d b:ℂ)),0))
    (fn : ∀ j,¬f j =ᶠ[𝓝 ((fun b=>(d b:ℂ)),0)] 0)
    (good : P→Prop)
    (gn : ∀ᶠ p in 𝓝 ((fun b=>(d b:ℂ)),0),good p) :
    ∃ s : B→ℝ,∃ h : ℝ,0<h ∧ good ((fun b=>(s b:ℂ)),h) ∧
      ∀ j,f j ((fun b=>(s b:ℂ)),h)≠0 := by
  classical
  let D (b : B) : ℂ := d b
  let re (x : E) : P := (fun k=>D k+x (some k),x none)
  let un (a : P) : E := fun k=>match k with
    | none => a.2
    | some k => a.1 k-D k
  have re0 : re 0=(D,0) := by simp [re]
  have un0 : un (D,0)=0 := by
    funext k; cases k <;> simp [un]
  have inv (a : P) : re (un a)=a := by
    refine Prod.ext ?_ rfl
    funext k
    change D k+(a.1 k-D k)=a.1 k
    ring
  have aR : AnalyticAt ℂ re (0:E) := by
    apply AnalyticAt.prod
    · apply analyticAt_pi_iff.mpr
      intro k
      let π : E→L[ℂ]ℂ := ContinuousLinearMap.proj (some k)
      exact analyticAt_const.add (π.analyticAt 0)
    · let π : E→L[ℂ]ℂ := ContinuousLinearMap.proj (none:Option B)
      exact π.analyticAt 0
  have cU : Continuous un := by
    apply continuous_pi
    intro k; cases k
    · exact continuous_snd
    · exact ((continuous_apply _).comp continuous_fst).sub continuous_const
  let g (j : J) := f j ∘ re
  have ga (j : J) : AnalyticAt ℂ (g j) 0 :=
    (show AnalyticAt ℂ (f j) (re 0) by rw [re0]; exact fa j).comp aR
  have gn' (j : J) : ¬g j =ᶠ[𝓝 0] 0 := by
    intro e
    have t : Tendsto un (𝓝 (D,0)) (𝓝 0) := by rw [←un0]; exact cU.continuousAt
    apply fn j
    filter_upwards [t.eventually e] with a ha
    change f j (re (un a))=0 at ha
    rwa [inv] at ha
  let H (x : E) := ∏ j : J, g j x
  have HA : AnalyticAt ℂ H 0 := Finset.univ.analyticAt_prod (fun j _=>ga j)
  have HN : ¬H =ᶠ[𝓝 0] 0 :=
    seed_analytic_finite_germs_product_nonzero Finset.univ g (0:E) (fun j _=>ga j) (fun j _=>gn' j)
  have tr : Tendsto re (𝓝 (0:E)) (𝓝 (D,0)) := by rw [←re0]; exact aR.continuousAt
  obtain ⟨ε,ep,hp⟩ := Metric.eventually_nhds_iff.mp (tr.eventually gn)
  obtain ⟨x,xp,xr,hn⟩ := seed_analytic_nonzero_germ_positive_real_point H HA HN ε ep
  have xm : dist x 0<ε := by
    rw [dist_zero_right]
    exact (pi_norm_lt_iff ep).mpr xp
  let s (b : B) := d b+(x (some b)).re
  let h := (x none).re
  have hp' : 0<h := by obtain ⟨r,rp,rE⟩ := xr none; simpa [h,rE] using rp
  have Eq : re x=((fun k=>(s k:ℂ)),(h:ℂ)) := by
    refine Prod.ext ?_ ?_
    · funext k
      obtain ⟨r,_,e⟩ := xr (some k)
      simp only [re,s,D,e,Complex.ofReal_re,Complex.ofReal_add]
    · obtain ⟨r,_,e⟩ := xr none
      simp only [re,h,e,Complex.ofReal_re]
  refine ⟨s,h,hp',Eq ▸ hp xm,?_⟩
  intro j ez
  apply hn
  change (∏ j',g j' x)=0
  apply Finset.prod_eq_zero (i:=j) (Finset.mem_univ j)
  change f j (re x)=0
  rwa [Eq]

#print axioms seed_positive_parameter_point_avoids_finitely_many_germs
end
end LeanSuite.PPTSlot
