import Suite.PPTV24GrowingSeedTwoParameterChart
namespace LeanSuite.PPTSlot
open scoped BigOperators Topology
open Filter
noncomputable section
set_option maxHeartbeats 1600000
variable {B : Type} [Fintype B] [DecidableEq B]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)
local notation "S" => ℂ × E
theorem seed_two_parameter_chart_locally_inj (d s : B→ℂ) (i : B) (p : E)
    (D : E→L[ℂ]E) (df : HasStrictFDerivAt (seedCollisionPivotMap d s (seedComplexOff d s) i 1) D p)
    (di : Function.Injective D)
    (fa : AnalyticAt ℂ (seedCollisionPivotMap d s (seedComplexOff d s) i 1) p) :
    ∃ U : Set S, U∈𝓝 (0,p) ∧ Set.InjOn (seedTwoParameterChart d s i) U := by
  let f := seedCollisionPivotMap d s (seedComplexOff d s) i 1
  let j : S := (0,p)
  let fL := ContinuousLinearMap.fst ℂ ℂ E
  let sL := ContinuousLinearMap.snd ℂ ℂ E
  let aCLM := seedMoveCorrection d i
  have ca : AnalyticAt ℂ (fun q : S=>aCLM q.2) j := by
    change AnalyticAt ℂ (aCLM ∘ sL) j
    exact (seedMoveCorrection_analytic d i p).comp (sL.analyticAt j)
  have fca : AnalyticAt ℂ (f ∘ sL) j := fa.comp (sL.analyticAt j)
  have ff : AnalyticAt ℂ (seedTwoParameterChart d s i) j := by
    have hh := (fL.analyticAt j).prod (fca.add ((fL.analyticAt j).smul ca))
    exact hh
  have H := (fL.hasStrictFDerivAt (x:=j)).prodMk
    ((df.comp j (sL.hasStrictFDerivAt (x:=j))).add
      ((fL.hasStrictFDerivAt (x:=j)).smul ca.hasStrictFDerivAt))
  let D' : S→L[ℂ]S := fL.prod (D.comp sL+fL.smulRight (aCLM p))
  have h' : HasStrictFDerivAt (seedTwoParameterChart d s i) D' j := by
    simpa [D',fL,sL,j,aCLM] using H
  have hi : Function.Injective D' := by
    have kk : LinearMap.ker (D':S→ₗ[ℂ]S)=⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro w e
      have e1 : w.1=0 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      have a : D w.2=0 := by simpa [D',fL,sL,e1] using e2
      exact Prod.ext e1 (di (a.trans (D.map_zero).symm))
    exact LinearMap.ker_eq_bot.mp kk
  have pr : Function.Injective (D' : S→ₗ[ℂ]S) := hi
  have su : Function.Surjective (D' : S→ₗ[ℂ]S) := LinearMap.injective_iff_surjective.mp pr
  let e := ContinuousLinearEquiv.ofBijective D' (LinearMap.ker_eq_bot.mpr pr) (LinearMap.range_eq_top.mpr su)
  have eq : (e:S→L[ℂ]S)=D' := ContinuousLinearMap.ext (fun _=>rfl)
  have h0 : HasStrictFDerivAt (seedTwoParameterChart d s i) (e:S→L[ℂ]S) j := eq ▸ h'
  let U := h0.toPartialHomeomorph (seedTwoParameterChart d s i)
  exact ⟨U.source,U.open_source.mem_nhds h0.mem_toPartialHomeomorph_source,U.injOn⟩


#print axioms seed_two_parameter_chart_locally_inj
end
end LeanSuite.PPTSlot
