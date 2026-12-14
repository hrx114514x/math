import Suite.PPTV24QuantSourceD0Vanish
import Suite.PPTV22LinkMarginals
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
open LeanSuite.GlueV10 (marginalL form)
noncomputable section
variable {L D Y : Type} [Fintype L] [Fintype D] [Fintype Y]

theorem quant_source_marginal_pair_tensor
    (v v' : L→ℂ) (w w' : D→ℂ) (R : Matrix (D×Y) (D×Y) ℂ) :
    marginalL (entryContract (pairOuter (prodVec v w) (prodVec v' w')) R)=
      form (marginalL R) (star w) (star w') • pairOuter v v' := by
  ext a b
  simp only [marginalL,entryContract,Matrix.of_apply,pairOuter,prodVec,
    Matrix.smul_apply,smul_eq_mul,star_mul']
  change (∑ y,∑ i,∑ j,v a*w i*(star (v' b)*star (w' j))*R (i,y) (j,y))=
    form (marginalL R) (star w) (star w')*(v a*star (v' b))
  simp only [form,dotProduct,Matrix.mulVec,star_star,Pi.star_apply,
    marginalL,Finset.sum_mul,Finset.mul_sum]
  let F (y : Y) (i j : D) := w i * R (i,y) (j,y) * star (w' j) * (v a * star (v' b))
  have ch (y : Y) (i j : D) :
      v a*w i*(star (v' b)*star (w' j))*R (i,y) (j,y)=F y i j := by dsimp [F]; ring
  simp only [ch]
  calc
    _ = ∑ i,∑ y,∑ j,F y i j := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro y _
      dsimp [F]
      ring

theorem quant_source_pair_outer_form
    (u v g h : L→ℂ) : form (pairOuter u v) g h=(star g ⬝ᵥ u)*(star v ⬝ᵥ h) := by
  simp only [form,Matrix.mulVec,dotProduct,pairOuter,Pi.star_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem quant_source_pair_outer_trace
    (u v : L→ℂ) : (pairOuter u v).trace=star v ⬝ᵥ u := by
  simp only [Matrix.trace,Matrix.diag_apply,pairOuter,dotProduct,Pi.star_apply,mul_comm]

theorem quant_source_tensor_outer_factor
    (v v' : L→ℂ) (w w' : D→ℂ) :
    pairOuter (prodVec v w) (prodVec v' w')=(pairOuter v v')⊗ₖ(pairOuter w w') := by
  ext a b
  simp only [pairOuter,prodVec,Matrix.kronecker_apply,Matrix.kroneckerMap_apply,star_mul']
  ring

#print axioms quant_source_marginal_pair_tensor
end
end LeanSuite.PPTSlot

