import Suite.PPTV24QuantSourceMarginalAtom
import Suite.PPTV24QuantSourceTraceScalar
import Suite.GlueV12MarginalQ
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
open LeanSuite.GlueV10 (marginalL form form_smulM marginalL_add)
noncomputable section
variable {L D Y : Type} [Fintype L] [Fintype D] [Fintype Y]
local notation "M" => Matrix (L×D) (L×D) ℂ
local notation "N" => Matrix (D×Y) (D×Y) ℂ

def quantSourceTestMass (R : N) (C : M) (x y : L→ℂ) : ℂ :=
  form (marginalL (entryContract C R)) x y

theorem quant_source_test_mass_add (R : N) (C E : M) (x y : L→ℂ) :
    quantSourceTestMass R (C+E) x y=quantSourceTestMass R C x y+quantSourceTestMass R E x y := by
  classical
  simp only [quantSourceTestMass,quant_source_entryContract_add_left,marginalL_add,form,
    Matrix.add_mulVec,dotProduct_add]

theorem quant_source_test_mass_sum {T : Type} [Fintype T] (R : N) (C : T→M) (x y : L→ℂ) :
    quantSourceTestMass R (∑ i,C i) x y=∑ i,quantSourceTestMass R (C i) x y := by
  classical
  simp only [quantSourceTestMass,quant_entryContract_sum_left,quant_marginal_sum_left]
  change star x ⬝ᵥ ((∑ i,marginalL (entryContract (C i) R))*ᵥy)=_
  rw [show (∑ i,marginalL (entryContract (C i) R))*ᵥy = ∑ i,marginalL (entryContract (C i) R)*ᵥy
      from quant_source_sum_mulVec _ _]
  exact slotEvaluation_sum x (fun i=>marginalL (entryContract (C i) R)*ᵥy)

theorem quant_source_marginalL_smul (t : ℂ) (X : Matrix (L×Y) (L×Y) ℂ) :
    marginalL (t•X)=t•marginalL X := by
  ext a b
  simp only [marginalL,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]

theorem quant_source_test_mass_smul (R : N) (C : M) (t : ℂ) (x y : L→ℂ) :
    quantSourceTestMass R (t•C) x y=t*quantSourceTestMass R C x y := by
  classical
  simp only [quantSourceTestMass,entryContract_smul_left_actual,quant_source_marginalL_smul,form_smulM]

theorem quant_source_test_mass_zero (R : N) (x y : L→ℂ) : quantSourceTestMass R 0 x y=0 := by
  simp [quantSourceTestMass,entryContract,marginalL,form,Matrix.mulVec,dotProduct]

theorem quant_source_test_mass_dyad (R : N)
    (v v' : L→ℂ) (w w' : D→ℂ) (x y : L→ℂ) :
    quantSourceTestMass R ((pairOuter v v')⊗ₖ(pairOuter w w')) x y=
      form (marginalL R) (star w) (star w') * ((star x ⬝ᵥ v)*(star v' ⬝ᵥ y)) := by
  rw [quantSourceTestMass,←quant_source_tensor_outer_factor,quant_source_marginal_pair_tensor,
    form_smulM,quant_source_pair_outer_form]

theorem quant_source_right_symmetric_split (H : Matrix L L ℂ) (w w' : D→ℂ) :
    H⊗ₖ(symmetricOuter w w')=(1/2:ℂ)•(H⊗ₖ(pairOuter w w')+H⊗ₖ(pairOuter w' w)) := by
  ext a b
  simp only [symmetricOuter,Matrix.kronecker_apply,Matrix.kroneckerMap_apply,
    Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  ring

theorem quant_source_left_symmetric_split (H : Matrix D D ℂ) (v v' : L→ℂ) :
    (symmetricOuter v v')⊗ₖH=(1/2:ℂ)•((pairOuter v v')⊗ₖH+(pairOuter v' v)⊗ₖH) := by
  ext a b
  simp only [symmetricOuter,Matrix.kronecker_apply,Matrix.kroneckerMap_apply,
    Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  ring

def quantSymMarginalForm (R : N) (w w' : D→ℂ) : ℂ :=
  (form (marginalL R) (star w) (star w')+form (marginalL R) (star w') (star w))/2

theorem quant_source_test_mass_right_symmetric (R : N)
    (v v' : L→ℂ) (w w' : D→ℂ) (x y : L→ℂ) :
    quantSourceTestMass R ((pairOuter v v')⊗ₖ(symmetricOuter w w')) x y=
      quantSymMarginalForm R w w' * ((star x ⬝ᵥ v)*(star v' ⬝ᵥ y)) := by
  rw [quant_source_right_symmetric_split,quant_source_test_mass_smul,quant_source_test_mass_add,
    quant_source_test_mass_dyad,quant_source_test_mass_dyad]
  unfold quantSymMarginalForm
  ring

theorem quant_source_test_mass_both_symmetric (R : N)
    (v v' : L→ℂ) (w w' : D→ℂ) (x y : L→ℂ) :
    quantSourceTestMass R ((2:ℂ)•((symmetricOuter v v')⊗ₖ(symmetricOuter w w'))) x y=
      quantSymMarginalForm R w w' *
      ((star x ⬝ᵥ v)*(star v' ⬝ᵥ y)+(star x ⬝ᵥ v')*(star v ⬝ᵥ y)) := by
  rw [quant_source_left_symmetric_split,quant_source_test_mass_smul,quant_source_test_mass_smul,
    quant_source_test_mass_add,quant_source_test_mass_right_symmetric,quant_source_test_mass_right_symmetric]
  ring

#print axioms quant_source_test_mass_both_symmetric
end
end LeanSuite.PPTSlot

