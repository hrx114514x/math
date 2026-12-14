import Suite.PPTV15ChoiKraus
import Suite.PPTV15ProjectionMarginalBound
import Suite.PPTV15TensorPSD

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
open LeanSuite.GlueV10 (marginalL marginalR)
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
local notation "J" => Matrix (A×B) (A×B) ℂ

theorem actual_output_marginal (X : J) : mapFromChoi X 1=marginalR X := by
  ext b b'
  simp only [mapFromChoi,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,marginalR,Matrix.one_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single a]
  · simp
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

theorem actual_input_trace_marginal (X : J) (M : Matrix A A ℂ) :
    (mapFromChoi X M).trace=( (marginalL X)ᵀ*M).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,mapFromChoi,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,
    Matrix.mul_apply,Matrix.transpose_apply,marginalL,Finset.sum_mul]
  let f (a a' : A) (b : B) := M a a'*X (a,b) (a',b)
  change (∑ b, ∑ a, ∑ a', f a a' b) =
    ∑ a', ∑ a, ∑ b, X (a,b) (a',b)*M a a'
  calc
    _ = ∑ a, ∑ b, ∑ a', f a a' b := Finset.sum_comm
    _ = ∑ a, ∑ a', ∑ b, f a a' b := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ a', ∑ a, ∑ b, f a a' b := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl
      (fun _ _ => Finset.sum_congr rfl (fun _ _ => mul_comm _ _)))

theorem link_output_marginal_trace (X : J) :
    (marginalR X).trace=X.trace := by
  simp only [Matrix.trace,Matrix.diag_apply,marginalR,Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem link_input_marginal_trace (X : J) :
    (marginalL X).trace=X.trace := bobMarginal_trace X

theorem real_link_marginals_symmetric (X : J) (hl : ptLabel X=X) (hr : ptWord X=X) :
    (marginalL X)ᵀ=marginalL X ∧ (marginalR X)ᵀ=marginalR X := by
  constructor
  · ext a a'
    apply Finset.sum_congr rfl
    intro b _
    exact congrFun (congrFun hl (a,b)) (a',b)
  · ext b b'
    apply Finset.sum_congr rfl
    intro a _
    exact congrFun (congrFun hr (a,b)) (a,b')

#print axioms actual_input_trace_marginal
#print axioms actual_output_marginal
end
end LeanSuite.PPTSlot
