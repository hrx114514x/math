import Suite.PPTV24GrowingSeedComplexSimpleChart
import Suite.PPTV24GrowingSeedHzeroLabeledSimplicity
namespace LeanSuite.PPTSlot
open Filter
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 1600000
variable {B : Type} [Fintype B] [DecidableEq B]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)
local notation "S" => (B→ℂ) × E

def seedFullParameterChart (d : B→ℂ) (i : B) (x : S) : E :=
  seedComplexSimpleChart d x.1 (seedComplexOff d x.1) i 1 x.2

theorem seed_full_parameter_chart_analytic (d : B→ℂ) (i : B) (p : S) :
    AnalyticAt ℂ (seedFullParameterChart d i) p := by
  let c₀ := ContinuousLinearMap.snd ℂ (B→ℂ) E
  let hL : S→L[ℂ]ℂ := (ContinuousLinearMap.fst ℂ ℂ _).comp c₀
  let zL : S→L[ℂ]ℂ := (ContinuousLinearMap.fst ℂ ℂ _).comp
    ((ContinuousLinearMap.snd ℂ ℂ _).comp c₀)
  let tL : S→L[ℂ]ℂ := (ContinuousLinearMap.fst ℂ ℂ _).comp
    ((ContinuousLinearMap.snd ℂ ℂ _).comp ((ContinuousLinearMap.snd ℂ ℂ _).comp c₀))
  let yL (j : B) : S→L[ℂ]ℂ := (ContinuousLinearMap.proj j).comp
    ((ContinuousLinearMap.snd ℂ ℂ _).comp ((ContinuousLinearMap.snd ℂ ℂ _).comp
      ((ContinuousLinearMap.snd ℂ ℂ _).comp c₀)))
  let sL (j : B) : S→L[ℂ]ℂ := (ContinuousLinearMap.proj j).comp
    (ContinuousLinearMap.fst ℂ (B→ℂ) E)
  have offA (k j : B) : AnalyticAt ℂ (fun x : S=>seedComplexOff d x.1 k j) p := by
    by_cases e : k=j
    · simp only [seedComplexOff,e,if_true]; exact analyticAt_const
    · simp only [seedComplexOff,e,if_false]
      exact by simpa only [div_eq_mul_inv] using
        ((((sL j).analyticAt p).sub ((sL k).analyticAt p)).mul
          (analyticAt_const (v:=(d k-d j)⁻¹)))
  have botA : AnalyticAt ℂ (fun x=>∑ k,(tL x-sL k x)*yL k x) p := by
    exact Finset.univ.analyticAt_sum (fun k _=>((tL.analyticAt p).sub ((sL k).analyticAt p)).mul
      ((yL k).analyticAt p))
  have topA (k : B) : AnalyticAt ℂ (fun x=>(zL x+tL x*d k+(d k)^2)*yL k x +
      hL x*(∑ j,seedComplexOff d x.1 k j*yL j x)) p := by
    exact ((((zL.analyticAt p).add ((tL.analyticAt p).mul analyticAt_const)).add analyticAt_const).mul
      ((yL k).analyticAt p)).add ((hL.analyticAt p).mul
        (Finset.univ.analyticAt_sum (fun j _=>(offA k j).mul ((yL j).analyticAt p))))
  exact (hL.analyticAt p).prod (((yL i).analyticAt p).sub analyticAt_const |>.prod
    (botA.prod (analyticAt_pi_iff.mpr topA)))

#print axioms seed_full_parameter_chart_analytic
end
end LeanSuite.PPTSlot
