import Suite.PPTV24GrowingSeedAnalyticTangent
import Suite.PPTV24GrowingSeedAnalyticQuotient
import Suite.PPTV24GrowingSeedHalfTurn
namespace LeanSuite.PPTSlot
open scoped BigOperators Topology
open Filter
noncomputable section
set_option maxHeartbeats 1500000
variable {B : Type} [Fintype B] [DecidableEq B]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)

/-- In the literal collision curve, parameter h is v² times an
analytic unit, whose value is the square of the source coefficient Δ/w. -/
theorem seed_source_collision_actual_fold
    (d s : B→ℂ) (hd : Function.Injective d) (i j : B) (ij : i≠j)
    (si : s i= -(d i+d j)) (sj : s j≠s i) :
    let t := -(d i+d j)
    let Δ := d j-d i
    let w := t-s j
    ∃ g : ℂ→E, AnalyticAt ℂ g 0 ∧ g 0=(0,d i*d j,t,Pi.single i 1) ∧
      (∀ᶠ v in 𝓝 (0:ℂ), seedCollisionPivotMap d s (seedComplexOff d s) i 1 (g v)=(t+v,0,0,0)) ∧
      ∃ u : ℂ→ℂ, AnalyticAt ℂ u 0 ∧ u 0=(Δ/w)^2 ∧
        ∀ᶠ v in 𝓝 (0:ℂ), (g v).1=v^2*u v := by
  dsimp only
  let t := -(d i+d j)
  let Δ := d j-d i
  let w := t-s j
  let o := seedComplexOff d s
  have Δ0 : Δ≠0 := sub_ne_zero.mpr (fun eq=>ij (hd eq).symm)
  have w0 : w≠0 := sub_ne_zero.mpr (fun eq=>sj (eq.symm.trans si.symm))
  obtain ⟨g,ga,gd,g0,ge⟩ := seed_source_collision_analytic_tangent d s hd i j ij si sj
  let α (v : ℂ) := (g v).2.1+(t+v)*d j+(d j)^2
  let β (v : ℂ) := (g v).2.2.2 j
  let γ (v : ℂ) := ∑ k,o j k*(g v).2.2.2 k
  let zL : E→L[ℂ]ℂ := (ContinuousLinearMap.fst ℂ ℂ _).comp (ContinuousLinearMap.snd ℂ ℂ _)
  let yL (k : B) : E→L[ℂ]ℂ := (ContinuousLinearMap.proj k).comp
    ((ContinuousLinearMap.snd ℂ ℂ _).comp
      ((ContinuousLinearMap.snd ℂ ℂ _).comp (ContinuousLinearMap.snd ℂ ℂ _)))
  have za : AnalyticAt ℂ (fun v=>(g v).2.1) 0 := (zL.analyticAt (g 0)).comp ga
  have ya (k : B) : AnalyticAt ℂ (fun v=>(g v).2.2.2 k) 0 := ((yL k).analyticAt (g 0)).comp ga
  have aa : AnalyticAt ℂ α 0 := by
    exact (za.add ((analyticAt_const.add analyticAt_id).mul analyticAt_const)).add analyticAt_const
  have ba : AnalyticAt ℂ β 0 := ya j
  have ca : AnalyticAt ℂ γ 0 := Finset.univ.analyticAt_sum (fun k _=>analyticAt_const.mul (ya k))
  have a0 : α 0=0 := by unfold α; rw [g0]; dsimp [t]; ring
  have b0 : β 0=0 := by unfold β; rw [g0]; simp [Pi.single_apply,Ne.symm ij]
  have c0 : γ 0=w/Δ := by
    unfold γ
    rw [g0]
    change (∑ k,o j k*(Pi.single i (1:ℂ):B→ℂ) k)=_
    simp [o,seedComplexOff,Ne.symm ij,Pi.single_apply,mul_ite,Finset.sum_ite_eq',w,Δ,si,t]
  have zd : HasDerivAt (fun v=>(g v).2.1) (-d i) 0 := by
    exact (zL.hasStrictFDerivAt.comp_hasStrictDerivAt 0 gd).hasDerivAt
  have ad : HasDerivAt α Δ 0 := by
    have H := (zd.add (((hasDerivAt_id (0:ℂ)).const_add t).mul_const (d j))).add_const ((d j)^2)
    simpa [α,Δ,sub_eq_add_neg,add_comm] using H
  have bd : HasDerivAt β (-w⁻¹) 0 := by
    have H := (yL j).hasStrictFDerivAt.comp_hasStrictDerivAt 0 gd
    have HH := H.hasDerivAt
    have e : yL j ((0,-d i,1,(Pi.single j (-(t-s j)⁻¹):B→ℂ)):E)=-w⁻¹ := by
      change (Pi.single j (-(t-s j)⁻¹):B→ℂ) j=-w⁻¹
      simp [w]
    change HasDerivAt β (yL j _) 0 at HH
    rw [e] at HH
    exact HH
  obtain ⟨A,aA,Az,Aeq⟩ := seed_analytic_divide_single_zero α Δ aa a0 ad
  obtain ⟨B,bA,Bz,Beq⟩ := seed_analytic_divide_single_zero β (-w⁻¹) ba b0 bd
  let u : ℂ→ℂ := fun v=>-(A v*B v)/γ v
  have C0 : γ 0≠0 := by rw [c0]; exact div_ne_zero w0 Δ0
  refine ⟨g,ga,g0,ge,u,(aA.mul bA).neg.div ca C0,?_,?_⟩
  · unfold u
    rw [Az,Bz,c0]
    change -(Δ*(-w⁻¹))/(w/Δ)=(Δ/w)^2
    field_simp [Δ0,w0]
    ring
  · have hn : ∀ᶠ v in 𝓝 (0:ℂ), γ v≠0 := ca.continuousAt.eventually_ne C0
    filter_upwards [ge,hn] with v hv hv0
    have Tv : (g v).2.2.1=t+v := congrArg Prod.fst hv
    have H := congrArg (fun x : E=>x.2.2.2 j) hv
    change ((g v).2.1+(g v).2.2.1*d j+(d j)^2)*β v+(g v).1*γ v=0 at H
    rw [Tv] at H
    change α v*β v+(g v).1*γ v=0 at H
    rw [Aeq,Beq] at H
    unfold u
    rw [←mul_div_assoc]
    apply (eq_div_iff hv0).mpr
    linear_combination H

#print axioms seed_source_collision_actual_fold
end
end LeanSuite.PPTSlot
