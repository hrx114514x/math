import Suite.PPTV23GrowingSeedFormula
import Suite.PPTV15SeparableWitness

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {B : Type} [Fintype B] [DecidableEq B]

def growingSeedChart (z t : ℂ) : Fin 3→ℂ := fun i =>
  if i=0 then z else if i=1 then t else 1

theorem growing_seed_chart_true_kernel (d s : B→ℝ) (h : ℝ) (z t : ℂ) (y : B→ℂ)
    (top : ∀ b, (z+t*(d b:ℂ))*y b+∑ j,(growingSeedQ d s h b j:ℂ)*y j=0)
    (bottom : (∑ j,(t-(s j:ℂ))*y j)=0) :
    growingSeedGram d (growingSeedQ d s h) h s *ᵥ prodVec (growingSeedChart z t) y=0 := by
  let C := growingSeedColumns d (growingSeedQ d s h) h s
  have c : C *ᵥ prodVec (growingSeedChart z t) y=0 := by
    ext i
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_three,growingSeedColumns,
      growingSeedChart,show (1:Fin 3)≠0 by decide,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,
      if_true,if_false,prodVec,Pi.zero_apply,C]
    have one : (1:Fin 3)=(0:Fin 2).succ := rfl
    have two : (2:Fin 3)=((0:Fin 1).succ).succ := rfl
    cases i with
    | none =>
      simp only [Option.casesOn,seedColumnBottom,one,two,Fin.cases_zero,Fin.cases_succ,Complex.ofReal_zero,
        Complex.ofReal_mul,Complex.ofReal_neg,Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_add,one_mul]
      have B : (∑ j, t*y j) - (∑ j,(s j:ℂ)*y j)=0 := by simpa only [sub_mul,Finset.sum_sub_distrib] using bottom
      rw [← Finset.mul_sum] at B
      simp only [← Finset.mul_sum,mul_assoc,neg_mul,Finset.sum_neg_distrib]
      linear_combination (Real.sqrt h:ℂ)*B
    | some b =>
      simp only [Option.casesOn,seedColumnTop,one,two,Fin.cases_zero,Fin.cases_succ,apply_ite (fun x : ℝ => (x:ℂ)),
        Complex.ofReal_zero,Complex.ofReal_one,ite_mul,zero_mul,one_mul,Finset.sum_ite_eq',
        Finset.mem_univ,if_true]
      have sel (f : B→ℂ) : (∑ x,if b=x then f x else 0)=f b := by
        rw [Finset.sum_eq_single b]
        · simp
        · intro x _ h; simp [Ne.symm h]
        · simp
      simp only [sel]
      linear_combination top b
  change (Cᴴ*C) *ᵥ prodVec (growingSeedChart z t) y=0
  rw [← Matrix.mulVec_mulVec,c,Matrix.mulVec_zero]

theorem hzero_chart_singleton (d : B→ℝ) (i : B) :
    let t : ℂ := d i
    let z : ℂ := -(t*(d i:ℂ))-(d i:ℂ)^2
    let y : B→ℂ := Pi.single i 1
    (∀ b,(z+t*(d b:ℂ))*y b+∑ j,(growingSeedQ d d 0 b j:ℂ)*y j=0) ∧
      (∑ j,(t-(d j:ℂ))*y j)=0 := by
  dsimp only
  constructor
  · intro b
    simp only [Pi.single_apply]
    rw [Finset.sum_eq_single i]
    · by_cases e : b=i
      · subst b; simp [growingSeedQ]; ring
      · simp [e,growingSeedQ]
    · intro j _ h; simp [h]
    · simp
  · simp [Pi.single_apply,mul_ite,Finset.sum_ite_eq',Finset.sum_ite_eq]

#print axioms growing_seed_chart_true_kernel
#print axioms hzero_chart_singleton
end
end LeanSuite.PPTSlot
