import Suite.PPTV24GrowingSeedExactSplitFold
import Suite.PPTV24GrowingSeedRealFoldCurvature
namespace LeanSuite.PPTSlot
open scoped Topology
open Filter
noncomputable section
set_option maxHeartbeats 1200000
variable {B : Type} [Fintype B] [DecidableEq B]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)
theorem seed_source_collision_exact_curvature_with_fold (d s : B→ℂ)
    (hd : Function.Injective d) (rd : star d=d) (rs : star s=s) (i j : B) (ij : i≠j)
    (si : s i= -(d i+d j)) (sj : s j≠s i) :
    let t₀ := -(d i+d j)
    ∃ g : (ℂ × ℂ)→E, AnalyticAt ℂ g 0 ∧ g 0=(0,d i*d j,t₀,Pi.single i 1) ∧
      (∀ᶠ x in 𝓝 (0:ℂ × ℂ), seedCollisionPivotMap d (seedMoveCoordinate s i x.1)
        (seedComplexOff d (seedMoveCoordinate s i x.1)) i 1 (g x)=(t₀+x.2,0,0,0)) ∧
      (∀ᶠ x in 𝓝 (0:ℝ × ℝ), star (g (x.1,x.2))=g (x.1,x.2)) ∧
      (∀ᶠ a : ℂ in 𝓝 0,
        g (a,0)=(0,d i*d j,t₀,Pi.single i 1+Pi.single j (a/(t₀-s j))) ∧
        g (a,a)=(0,-(t₀+a)*d i-(d i)^2,t₀+a,Pi.single i 1)) ∧
      let H (x : ℝ × ℝ) := (g (x.1,x.2)).1.re
      ContDiffAt ℝ 2 H 0 ∧ HasDerivAt (fun v : ℝ=>H (0,v)) 0 0 ∧
      (∀ᶠ x in 𝓝 (0:ℝ × ℝ), 0 < deriv (deriv (fun v=>H (x.1,v))) x.2) ∧
      (∃ u : ℂ→ℂ, AnalyticAt ℂ u 0 ∧ u 0=((d j-d i)/(t₀-s j))^2 ∧
        ∀ᶠ v : ℂ in 𝓝 0, (g (0,v)).1=v^2*u v) := by
  dsimp only
  obtain ⟨g,ga,g0,ge,gr,gz,u,ua,u0,ug⟩ :=
    seed_source_collision_actual_exact_split_fold d s hd rd rs i j ij si sj
  refine ⟨g,ga,g0,ge,gr,gz,?_⟩
  dsimp only
  let H (x : ℝ × ℝ) := (g (x.1,x.2)).1.re
  let U (v : ℝ) := (u v).re
  let rc (x : ℝ × ℝ) : ℂ × ℂ := (x.1,x.2)
  have rcD : ContDiff ℝ 2 rc :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).prodMk
      (Complex.ofRealCLM.contDiff.comp contDiff_snd)
  have gc : ContDiffAt ℝ 2 g (0:ℂ × ℂ) := ga.contDiffAt.restrict_scalars ℝ
  have gp : ContDiffAt ℝ 2 (g∘rc) (0:ℝ × ℝ) := ContDiffAt.comp (f:=rc) (g:=g) (0:ℝ × ℝ) gc rcD.contDiffAt
  let pr : E →L[ℝ] ℂ := ContinuousLinearMap.fst ℝ ℂ _
  have hpr : ContDiffAt ℝ 2 (pr ∘ g ∘ rc) (0:ℝ × ℝ) :=
    ContDiffAt.comp (f:=g∘rc) (g:=pr) _ pr.contDiff.contDiffAt gp
  have Hp : ContDiffAt ℝ 2 H 0 :=
    ContDiffAt.comp (f:=pr∘g∘rc) (g:=Complex.reCLM) _ Complex.reCLM.contDiff.contDiffAt hpr
  have uc : ContDiffAt ℝ 2 u (0:ℂ) := ua.contDiffAt.restrict_scalars ℝ
  have uc2 : ContDiffAt ℝ 2 (u ∘ Complex.ofRealCLM) (0:ℝ) :=
    ContDiffAt.comp (f:=Complex.ofRealCLM) (g:=u) (0:ℝ) uc Complex.ofRealCLM.contDiff.contDiffAt
  have Up : ContDiffAt ℝ 2 U 0 :=
    ContDiffAt.comp (f:=u ∘ Complex.ofRealCLM) (g:=Complex.reCLM) _ Complex.reCLM.contDiff.contDiffAt uc2
  have rt : Tendsto Complex.ofReal (𝓝 (0:ℝ)) (𝓝 (0:ℂ)) := Complex.ofRealCLM.continuous.continuousAt
  have e : (fun v : ℝ => H (0,v)) =ᶠ[𝓝 0] fun v=>v^2*U v := by
    filter_upwards [rt.eventually ug] with v hv
    dsimp [H,U]
    have hh := congrArg Complex.re hv
    simpa [←Complex.ofReal_pow,Complex.mul_re] using hh
  have h0 := seed_fold_second_derivative (fun v : ℝ=>H (0,v)) U Up e
  let Δ : ℂ := d j-d i
  let w : ℂ := -(d i+d j)-s j
  have Δ0 : Δ≠0 := sub_ne_zero.mpr (fun e=>ij (hd e).symm)
  have w0 : w≠0 := sub_ne_zero.mpr (fun e=>sj (e.symm.trans si.symm))
  have dr (b : B) : star (d b)=d b := congrFun rd b
  have sr (b : B) : star (s b)=s b := congrFun rs b
  have Δr : star Δ=Δ := by simp only [Δ,star_sub,dr]
  have wr : star w=w := by simp only [w,star_sub,star_neg,star_add,dr,sr]
  obtain ⟨D,De⟩ := Complex.conj_eq_iff_real.mp Δr
  obtain ⟨W,We⟩ := Complex.conj_eq_iff_real.mp wr
  have D0 : D≠0 := fun e=>Δ0 (by rw [De,e,Complex.ofReal_zero])
  have W0 : W≠0 := fun e=>w0 (by rw [We,e,Complex.ofReal_zero])
  have U0 : U 0=(D/W)^2 := by
    change (u 0).re=_
    rw [u0,show d j-d i=Δ by rfl,show -(d i+d j)-s j=w by rfl,De,We,
      ←Complex.ofReal_div,←Complex.ofReal_pow,Complex.ofReal_re]
  have up : 0<U 0 := by rw [U0]; exact sq_pos_of_ne_zero (div_ne_zero D0 W0)
  refine ⟨Hp,?_,?_,u,ua,u0,ug⟩
  · have ud := (Up.differentiableAt (by norm_num)).hasDerivAt
    have idd : HasDerivAt id (1:ℝ) 0 := hasDerivAt_id 0
    have d : HasDerivAt (fun v : ℝ => v^2*U v) 0 0 := by simpa using (idd.pow 2).mul ud
    exact d.congr_of_eventuallyEq e
  ·
    have hp : 0 < deriv (deriv (fun v : ℝ=>H (0,v))) 0 := by rw [h0]; positivity
    have cont := seed_second_partial_contDiff H Hp
    exact (show Tendsto _ (𝓝 (0:ℝ × ℝ)) (𝓝 (deriv (deriv (fun v : ℝ=>H (0,v))) 0)) from cont).eventually
      (Ioi_mem_nhds hp)

#print axioms seed_source_collision_exact_curvature_with_fold
end
end LeanSuite.PPTSlot
