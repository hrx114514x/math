import Suite.PPTV24GrowingSeedFullParameterChart
import Suite.PPTV23GrowingSeedZeros
namespace LeanSuite.PPTSlot
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1000000
variable {B : Type} [Fintype B] [DecidableEq B]
local notation "E" => ℂ × ℂ × ℂ × (B→ℂ)

theorem seed_full_chart_actual_gram_kernel (d s : B→ℝ) (h : ℝ) (i : B) (p : E)
    (chart : seedFullParameterChart (fun k=>(d k:ℂ)) i ((fun k=>(s k:ℂ)),p)=((h:ℂ),0,0,0)) :
    p.2.2.2≠0 ∧
    growingSeedGram d (growingSeedQ d s h) h s *ᵥ
      prodVec (growingSeedChart p.2.1 p.2.2.1) p.2.2.2=0 := by
  let y := p.2.2.2
  let z := p.2.1
  let t := p.2.2.1
  let D : B→ℂ := fun k=>d k
  let S : B→ℂ := fun k=>s k
  have hp : p.1=(h:ℂ) := congrArg Prod.fst chart
  have hy : y i=1 := sub_eq_zero.mp (congrArg (fun a : E=>a.2.1) chart)
  have top (k : B) : (z+t*D k+(D k)^2)*y k+
      p.1*(∑ l,seedComplexOff D S k l*y l)=0 :=
    congrArg (fun a : E=>a.2.2.2 k) chart
  have bot : (∑ j,(t-S j)*y j)=0 := congrArg (fun a : E=>a.2.2.1) chart
  have yn : y≠0 := by
    intro e
    have f : y i=0 := congrFun e i
    exact one_ne_zero (hy.symm.trans f)
  have sumQ (k : B) : (∑ l,(growingSeedQ d s h k l:ℂ)*y l)=
      (D k)^2*y k+(h:ℂ)*(∑ l,seedComplexOff D S k l*y l) := by
    have eq (l : B) : (growingSeedQ d s h k l:ℂ)*y l=
        (if k=l then (D k)^2*y l else 0)+(h:ℂ)*(seedComplexOff D S k l*y l) := by
      by_cases e : k=l
      · subst l
        simp [growingSeedQ,seedComplexOff,D]
      · simp only [growingSeedQ,seedComplexOff,e,if_false,zero_add,Complex.ofReal_div,
          Complex.ofReal_mul,Complex.ofReal_sub,D,S]
        ring
    simp_rw [eq]
    rw [Finset.sum_add_distrib,←Finset.mul_sum]
    have diag : (∑ l,if k=l then (D k)^2*y l else 0)=(D k)^2*y k := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ h; simp [Ne.symm h]
      · simp
    rw [diag]
  refine ⟨yn,growing_seed_chart_true_kernel d s h z t y ?_ bot⟩
  intro k
  rw [sumQ k]
  have H := top k
  rw [hp] at H
  linear_combination H

#print axioms seed_full_chart_actual_gram_kernel
end
end LeanSuite.PPTSlot
