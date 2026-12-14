import Suite.PPTV24QuantSourceMarginalAtom
import Suite.PPTV15ChainCompression
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
open LeanSuite.GlueV10 (marginalL form)
noncomputable section
variable {L D Y : Type} [Fintype L] [Fintype D] [Fintype Y]
local notation "M" => Matrix (L×D) (L×D) ℂ
local notation "N" => Matrix (D×Y) (D×Y) ℂ

theorem quant_source_entryContract_add_left (H K : M) (R : N) :
    entryContract (H+K) R=entryContract H R+entryContract K R := by
  ext a b
  simp [entryContract,add_mul,Finset.sum_add_distrib]

theorem quant_source_trace_linear_sum {T : Type} [Fintype T]
    (F : T→M) (R : N) :
    (entryContract (∑ i,F i) R).trace=∑ i,(entryContract (F i) R).trace := by
  classical
  rw [quant_entryContract_sum_left,Matrix.trace_sum]

theorem quant_source_entryContract_tensor_trace
    (v v' : L→ℂ) (w w' : D→ℂ) (R : N) :
    (entryContract ((pairOuter v v')⊗ₖ(pairOuter w w')) R).trace=
      form (marginalL R) (star w) (star w') * (star v' ⬝ᵥ v) := by
  classical
  rw [← quant_source_tensor_outer_factor, ←link_input_marginal_trace,
    quant_source_marginal_pair_tensor,Matrix.trace_smul,quant_source_pair_outer_trace,smul_eq_mul]

theorem quant_source_entryContract_tensor_symmetric_trace
    (v v' : L→ℂ) (w w' : D→ℂ) (R : N) :
    (entryContract ((pairOuter v v')⊗ₖ(symmetricOuter w w')) R).trace=
      ((form (marginalL R) (star w) (star w')+form (marginalL R) (star w') (star w))/2) *
        (star v' ⬝ᵥ v) := by
  classical
  have h :
      (pairOuter v v')⊗ₖ(symmetricOuter w w')=
        (1/2:ℂ)•((pairOuter v v')⊗ₖ(pairOuter w w')+(pairOuter v v')⊗ₖ(pairOuter w' w)) := by
    ext a b
    simp only [symmetricOuter,Matrix.kronecker_apply,Matrix.kroneckerMap_apply,
      Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
    ring
  rw [h,entryContract_smul_left_actual,quant_source_entryContract_add_left,Matrix.trace_smul,
    Matrix.trace_add,quant_source_entryContract_tensor_trace,quant_source_entryContract_tensor_trace,
    smul_eq_mul]
  ring

theorem quant_source_entryContract_symmetric_left_trace_zero
    (v v' : L→ℂ) (w w' : D→ℂ) (R : N)
    (h₁ : star v' ⬝ᵥ v=0) (h₂ : star v ⬝ᵥ v'=0) :
    (entryContract ((symmetricOuter v v')⊗ₖ(symmetricOuter w w')) R).trace=0 := by
  classical
  have h :
      (symmetricOuter v v')⊗ₖ(symmetricOuter w w')=
        (1/2:ℂ)•((pairOuter v v')⊗ₖ(symmetricOuter w w')+(pairOuter v' v)⊗ₖ(symmetricOuter w w')) := by
    ext a b
    simp only [symmetricOuter,Matrix.kronecker_apply,Matrix.kroneckerMap_apply,
      Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
    ring
  rw [h,entryContract_smul_left_actual,quant_source_entryContract_add_left,Matrix.trace_smul,
    Matrix.trace_add,quant_source_entryContract_tensor_symmetric_trace,quant_source_entryContract_tensor_symmetric_trace,
    h₁,h₂]
  simp

#print axioms quant_source_entryContract_symmetric_left_trace_zero
end
end LeanSuite.PPTSlot

