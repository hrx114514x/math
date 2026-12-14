import Suite.PPTV15EntryContract
import Suite.PPTV15RealAssembly

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {D B : Type} [Fintype D] [Fintype B]
local notation "M" => Matrix D D ℂ
local notation "N" => Matrix (D×B) (D×B) ℂ
local notation "form" => LeanSuite.GlueV10.form

def bobMarginal (X : N) : M := Matrix.of fun d e => ∑ b, X (d,b) (e,b)

theorem trace_contractLocal (C : M) (X : N) :
    (contractLocal C X).trace=(Cᵀ*bobMarginal X).trace := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply,contractLocal,Matrix.of_apply,Matrix.mul_apply,Matrix.transpose_apply,
    bobMarginal,Finset.mul_sum]
  calc
    (∑ b : B, ∑ d, ∑ e, C d e * X (d,b) (e,b)) =
        ∑ d, ∑ b : B, ∑ e, C d e * X (d,b) (e,b) := Finset.sum_comm
    _ = ∑ d, ∑ e, ∑ b : B, C d e * X (d,b) (e,b) := by
      apply Finset.sum_congr rfl
      intro d _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem rank1_contraction_expectation (a : D→ℂ) (ha : ∀ i, star (a i)=a i) (X : N) :
    (contractLocal (pairOuter a a) X).trace=form (bobMarginal X) a a := by
  have e : (pairOuter a a)ᵀ=pairOuter a a := by
    ext i j
    simp [Matrix.transpose_apply,pairOuter,ha,mul_comm]
  rw [trace_contractLocal,e]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,pairOuter,LeanSuite.GlueV10.form,dotProduct,
    Matrix.mulVec,Pi.star_apply,ha,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro e _
  ring

#print axioms trace_contractLocal
#print axioms rank1_contraction_expectation
end
end LeanSuite.PPTSlot
