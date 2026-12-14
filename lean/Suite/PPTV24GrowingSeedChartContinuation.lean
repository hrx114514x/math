import Suite.PPTV24GrowingSeedChartDerivative
namespace LeanSuite.PPTSlot
open scoped BigOperators Topology
open Filter
noncomputable section
set_option maxHeartbeats 1600000
variable {B : Type} [Fintype B] [DecidableEq B]
local notation "E" => ℝ×ℝ×ℝ×(B→ℝ)

theorem seedChartReal_continuation (d s : B→ℝ) (off : B→B→ℝ)
    (i : B) (c z t : ℝ) (y : B→ℝ)
    (yn : y i=c) (bot : (∑ j,(t-s j)*y j)=0)
    (top : ∀ k, (z+t*d k+(d k)^2)*y k=0)
    (inj : ∀ ξ τ : ℝ, ∀ η : B→ℝ, η i=0 →
      ((∑ j,(t-s j)*η j)+τ*(∑ j,y j)=0) →
      (∀ k,(z+t*d k+(d k)^2)*η k+(ξ+τ*d k)*y k=0) →
      ξ=0∧τ=0∧η=0) :
    ∃ g : ℝ→E, ContinuousAt g 0 ∧ g 0=(0,z,t,y) ∧
      ∀ᶠ h in 𝓝 (0:ℝ), seedChartRealMap d s off i c (g h)=(h,0,0,0) := by
  let f := seedChartRealMap d s off i c
  let p : E := (0,z,t,y)
  have ep : f p=0 := by
    dsimp [f,seedChartRealMap,p]
    simp [yn,bot,top]
    rfl
  obtain ⟨D,dF,dEq⟩ := seedChartRealMap_strict_derivative d s off i c z t y
  have di : Function.Injective D := by
    have dk : LinearMap.ker (D : E→ₗ[ℝ]E)=⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro w hw
      have e := (dEq w).symm.trans hw
      have h0 : w.1=0 := congrArg Prod.fst e
      have yi : w.2.2.2 i=0 := congrArg (fun p : E=>p.2.1) e
      have be : (∑ j,(t-s j)*w.2.2.2 j)+w.2.2.1*(∑ j,y j)=0 :=
        congrArg (fun p : E=>p.2.2.1) e
      have te (k : B) : (z+t*d k+(d k)^2)*w.2.2.2 k+(w.2.1+w.2.2.1*d k)*y k=0 := by
        have ed := congrArg (fun p : E=>p.2.2.2 k) e
        change _ + w.1*(∑ j,off k j*y j)=0 at ed
        simpa [h0] using ed
      obtain ⟨a,b,c⟩ := inj w.2.1 w.2.2.1 w.2.2.2 yi be te
      exact Prod.ext h0 (Prod.ext a (Prod.ext b c))
    exact LinearMap.ker_eq_bot.mp dk
  obtain ⟨g,gc,gp,gr⟩ := quantitative_local_inverse_of_injective_derivative f p D dF di
  let j : ℝ→E := fun h=>(h,0,0,0)
  have jc : ContinuousAt j 0 :=
    continuous_id.continuousAt.prodMk continuous_const.continuousAt
  have je : j 0=f p := ep.symm
  refine ⟨g∘j,?_,?_,?_⟩
  · exact (show ContinuousAt g (j 0) by rw [je]; exact gc).comp jc
  · change g (j 0)=p
    rw [je]
    exact gp
  · have jt : Tendsto j (𝓝 0) (𝓝 (f p)) := by
      rw [←je]
      exact jc
    exact jt.eventually gr

#print axioms seedChartReal_continuation
end
end LeanSuite.PPTSlot
