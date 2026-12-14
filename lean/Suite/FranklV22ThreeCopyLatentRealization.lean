import Suite.FranklV22ThreeCopyConditionalOptimizer
import Suite.FranklV22ThreeCopyTupleUnion

namespace FranklV22ThreeCopyLatentRealization
open Set Finset FranklV22ThreeCopyConditionalOptimizer FranklV10ShiftTensor
open FranklV10MaskedCoarsen FranklV10Coupling
noncomputable section
universe u v
variable {A : Type u} {B : Type v} [Fintype A] [Fintype B] [DecidableEq B]

theorem conditional_mixture_actual (j : ℕ) (f : (Fin j→A)→B) (p : A→ℝ) (y : B→ℝ)
    (hxy : (p,y)∈conditionalDomain j f p) :
    ∃ (T : Type (max u v)) (_ : Fintype T) (w : T→ℝ) (r : T→A→ℝ),
      (∀ t,0<w t ∧ r t∈stdSimplex ℝ A) ∧ (∑ t,w t)=1 ∧
      (∀ x,∑ t,w t*r t x=p x) ∧
      ∀ b,∑ t,w t*outcome j f (r t) b=y b := by
  obtain ⟨T,hT,z,w,hS,_,hw,hm,hz⟩ := eq_pos_convex_span_of_mem_convexHull hxy.1
  letI : Fintype T := hT
  have hh (t : T) : ∃ a : A→ℝ, a∈stdSimplex ℝ A ∧ (a,outcome j f a)=z t :=
    hS ⟨t,rfl⟩
  choose r hr hzr using hh
  refine ⟨T,hT,w,r,fun t => ⟨hw t,hr t⟩,hm,?_,?_⟩
  · intro x
    have h := congrArg (fun xy : (A→ℝ)×(B→ℝ) => xy.1 x) hz
    change (∑ t,w t • z t).1 x=p x at h
    rw [Prod.fst_sum] at h
    simpa only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,←hzr] using h
  · intro b
    have h := congrArg (fun xy : (A→ℝ)×(B→ℝ) => xy.2 b) hz
    change (∑ t,w t • z t).2 b=y b at h
    rw [Prod.snd_sum] at h
    simpa only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,←hzr] using h

end
end FranklV22ThreeCopyLatentRealization
#print axioms FranklV22ThreeCopyLatentRealization.conditional_mixture_actual
