import Suite.PPTV24GrowingSeedTwoParameterChart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
namespace LeanSuite.PPTSlot
open scoped Topology BigOperators
open Filter
noncomputable section

theorem seed_real_inverse_equivariance {E : Type} [TopologicalSpace E]
    (F J G : E→E) (p : E) (jp : J p=p) (cj : ContinuousAt J p)
    (equiv : ∀ x,F (J x)=J (F x))
    (s : Set E) (sp : s∈𝓝 p) (si : Set.InjOn F s)
    (g0 : Tendsto G (𝓝 (F p)) (𝓝 p)) (ge : ∀ᶠ x in 𝓝 (F p),F (G x)=x) :
    ∀ᶠ x in 𝓝 (F p), J x=x → J (G x)=G x := by
  have JG : Tendsto (J∘G) (𝓝 (F p)) (𝓝 p) := by
    have H : Tendsto (J∘G) (𝓝 (F p)) (𝓝 (J p)) := (show Tendsto J (𝓝 p) (𝓝 (J p)) from cj).comp g0
    rwa [jp] at H
  filter_upwards [g0.eventually sp,JG.eventually sp,ge] with x hg hj he eq
  apply si hj hg
  change F (J (G x))=F (G x)
  rw [equiv,he,eq]

variable {B : Type} [Fintype B] [DecidableEq B]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)
local notation "S" => ℂ × E

theorem seed_complex_off_star (d s : B→ℂ) (i j : B) :
    star (seedComplexOff d s i j)=seedComplexOff (star d) (star s) i j := by
  by_cases h : i=j <;> simp [seedComplexOff,h,Pi.star_apply]

theorem seed_pivot_chart_star (d s : B→ℂ) (i : B) (p : E) :
    seedCollisionPivotMap (star d) (star s) (seedComplexOff (star d) (star s)) i 1 (star p)=
      star (seedCollisionPivotMap d s (seedComplexOff d s) i 1 p) := by
  simp only [seedCollisionPivotMap,Prod.star_def,Pi.star_apply,star_sub,star_one,star_sum,
    star_mul',star_add,star_pow,seed_complex_off_star]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  funext k
  simp only [Pi.star_apply,star_sum,star_mul',star_add,star_pow,seed_complex_off_star]

theorem seed_two_parameter_star_commutes (d s : B→ℂ) (i : B)
    (rd : star d=d) (rs : star s=s) (p : S) :
    seedTwoParameterChart d s i (star p)=star (seedTwoParameterChart d s i p) := by
  have P (a : ℂ) : seedMoveCoordinate s i (star a)=star (seedMoveCoordinate s i a) := by
    funext k
    have ee : star (s k)=s k := congrFun rs k
    simp only [seedMoveCoordinate,Pi.add_apply,Pi.smul_apply,Pi.star_apply,smul_eq_mul,star_add,star_mul',ee]
    by_cases e : k=i <;> simp [Pi.single_apply,e]
  obtain ⟨a,v⟩ := p
  change seedTwoParameterChart d s i (star a,star v)=star (seedTwoParameterChart d s i (a,v))
  rw [seedTwoParameterChart_actual,seedTwoParameterChart_actual,P]
  have Q := seed_pivot_chart_star d (seedMoveCoordinate s i a) i v
  rw [rd] at Q
  rw [Q]
  rfl

#print axioms seed_real_inverse_equivariance
#print axioms seed_two_parameter_star_commutes
end
end LeanSuite.PPTSlot
