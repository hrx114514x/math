import Suite.PPTV24GrowingSeedCollisionDerivative
import Suite.PPTV24GrowingSeedAnalyticInverse
namespace LeanSuite.PPTSlot
open scoped BigOperators Topology
open Filter
noncomputable section
set_option maxHeartbeats 1500000
variable {B : Type} [Fintype B] [DecidableEq B]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)

theorem seedCollisionPivotMap_analytic (d s : B→ℂ) (h : B→B→ℂ) (i : B) (c : ℂ) (p : E) :
    AnalyticAt ℂ (seedCollisionPivotMap d s h i c) p := by
    let hL : E→L[ℂ]ℂ := ContinuousLinearMap.fst ℂ ℂ _
    let zL : E→L[ℂ]ℂ := (ContinuousLinearMap.fst ℂ ℂ _).comp (ContinuousLinearMap.snd ℂ ℂ _)
    let tL : E→L[ℂ]ℂ := (ContinuousLinearMap.fst ℂ ℂ _).comp
      ((ContinuousLinearMap.snd ℂ ℂ _).comp (ContinuousLinearMap.snd ℂ ℂ _))
    let yL (j : B) : E→L[ℂ]ℂ := (ContinuousLinearMap.proj j).comp
      ((ContinuousLinearMap.snd ℂ ℂ _).comp
        ((ContinuousLinearMap.snd ℂ ℂ _).comp (ContinuousLinearMap.snd ℂ ℂ _)))
    have botA : AnalyticAt ℂ (fun w=>∑ k,(tL w-s k)*yL k w) p := by
      apply Finset.univ.analyticAt_sum
      intro k _
      exact ((tL.analyticAt p).sub analyticAt_const).mul ((yL k).analyticAt p)
    have topA (k : B) : AnalyticAt ℂ
        (fun w=>(zL w+tL w*d k+(d k)^2)*yL k w +hL w*(∑ j,h k j*yL j w)) p := by
      exact ((((zL.analyticAt p).add ((tL.analyticAt p).mul analyticAt_const)).add analyticAt_const).mul
        ((yL k).analyticAt p)).add ((hL.analyticAt p).mul
          (Finset.univ.analyticAt_sum (fun j _=>analyticAt_const.mul ((yL j).analyticAt p))))
    exact (tL.analyticAt p).prod (((yL i).analyticAt p).sub (show AnalyticAt ℂ (fun _:E=>c) p from analyticAt_const) |>.prod
      (botA.prod (analyticAt_pi_iff.mpr topA)))


def seedComplexSimpleChart (d s : B→ℂ) (h : B→B→ℂ) (i : B) (c : ℂ) (w : E) : E :=
  (w.1,(seedCollisionPivotMap d s h i c w).2)

theorem seedComplexSimpleChart_continuation (d s : B→ℂ) (off : B→B→ℂ)
    (i : B) (c z t : ℂ) (y : B→ℂ)
    (yn : y i=c) (bot : (∑ j,(t-s j)*y j)=0)
    (top : ∀ k, (z+t*d k+(d k)^2)*y k=0)
    (inj : ∀ ξ τ : ℂ, ∀ η : B→ℂ, η i=0 →
      ((∑ j,(t-s j)*η j)+τ*(∑ j,y j)=0) →
      (∀ k,(z+t*d k+(d k)^2)*η k+(ξ+τ*d k)*y k=0) →
      ξ=0∧τ=0∧η=0) :
    ∃ g : ℂ→E, AnalyticAt ℂ g 0 ∧ g 0=(0,z,t,y) ∧
      ∀ᶠ h in 𝓝 (0:ℂ), seedComplexSimpleChart d s off i c (g h)=(h,0,0,0) := by
  let f := seedComplexSimpleChart d s off i c
  let p : E := (0,z,t,y)
  have ep : f p=0 := by
    dsimp [f,seedComplexSimpleChart,seedCollisionPivotMap,p]
    simp [yn,bot,top]
    rfl
  obtain ⟨D,dF,dEq⟩ := seedCollisionPivotMap_strict_derivative d s off i c z t y
  let hL := ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ × (B→ℂ))
  let sL := ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ × (B→ℂ))
  let D' := hL.prod (sL.comp D)
  have H : HasStrictFDerivAt f D' p :=
    (hL.hasStrictFDerivAt (x:=p)).prodMk (sL.hasStrictFDerivAt.comp p dF)
  have di : Function.Injective D' := by
    have dk : LinearMap.ker (D' : E→ₗ[ℂ]E)=⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro w hw
      have h0 : w.1=0 := congrArg Prod.fst hw
      have e := congrArg Prod.snd hw
      change (D w).2=0 at e
      rw [dEq] at e
      have yi : w.2.2.2 i=0 := congrArg Prod.fst e
      have be : (∑ j,(t-s j)*w.2.2.2 j)+w.2.2.1*(∑ j,y j)=0 :=
        congrArg (fun p : ℂ × ℂ × (B→ℂ)=>p.2.1) e
      have te (k : B) : (z+t*d k+(d k)^2)*w.2.2.2 k+(w.2.1+w.2.2.1*d k)*y k=0 := by
        have ed := congrArg (fun p : ℂ × ℂ × (B→ℂ)=>p.2.2 k) e
        change _ + w.1*(∑ j,off k j*y j)=0 at ed
        simpa [h0] using ed
      obtain ⟨a,b,c⟩ := inj w.2.1 w.2.2.1 w.2.2.2 yi be te
      exact Prod.ext h0 (Prod.ext a (Prod.ext b c))
    exact LinearMap.ker_eq_bot.mp dk
  have fA : AnalyticAt ℂ f p :=
    (hL.analyticAt p).prod (AnalyticAt.comp (g:=sL) (f:=seedCollisionPivotMap d s off i c)
      (sL.analyticAt _) (seedCollisionPivotMap_analytic d s off i c p))
  obtain ⟨S,eS,G,gc,gd,gp,gr⟩ := seed_complex_local_inverse_smooth f p D' H di fA
  let j : ℂ→E := fun h=>(h,0,0,0)
  have jc : AnalyticAt ℂ j 0 := analyticAt_id.prod analyticAt_const
  have je : j 0=f p := ep.symm
  refine ⟨G∘j,?_,?_,?_⟩
  · exact (show AnalyticAt ℂ G (j 0) by rw [je]; exact gc).comp jc
  · change G (j 0)=p
    rw [je]
    exact gp
  · have jt : Tendsto j (𝓝 0) (𝓝 (f p)) := by rw [←je]; exact jc.continuousAt
    exact jt.eventually gr

#print axioms seedComplexSimpleChart_continuation
end
end LeanSuite.PPTSlot
