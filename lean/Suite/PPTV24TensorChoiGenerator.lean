import Suite.PPTV24FlagGeneratorDerivative
import Suite.PPTV24ProbeTensorMarkovProperties

namespace LeanSuite.PPTSlot
open scoped Matrix Matrix.L2OpNorm ComplexOrder BigOperators
noncomputable section

private theorem matrix_from_entries {I : Type} [Fintype I] [DecidableEq I]
    (X : Matrix I I ℂ) :
    (∑ i : I, ∑ j : I, X i j • Matrix.stdBasisMatrix i j (1:ℂ))=X := by
  ext i j
  simp [Matrix.sum_apply,Matrix.smul_apply,Matrix.stdBasisMatrix,smul_eq_mul,
    mul_ite,ite_and,Finset.sum_ite_irrel,eq_comm]

private def matrixEntryCLM {I : Type} [Fintype I] [DecidableEq I] (i j : I) :
    Matrix I I ℂ→L[ℝ]ℂ :=
  LinearMap.toContinuousLinearMap ({
    toFun := fun X=>X i j
    map_add' := by intros; rfl
    map_smul' := by intros; rfl } : Matrix I I ℂ→ₗ[ℝ]ℂ)

private theorem matrix_entry_derivative {I : Type} [Fintype I] [DecidableEq I]
    {U : ℝ→Matrix I I ℂ} {X : Matrix I I ℂ} (D : HasDerivAt U X 0) (i j : I) :
    HasDerivAt (fun t=>U t i j) (X i j) 0 :=
  (matrixEntryCLM i j).hasFDerivAt.comp_hasDerivAt 0 D

private theorem matrix_derivative_of_entries {I : Type} [Fintype I] [DecidableEq I]
    (U : ℝ→Matrix I I ℂ) (X : Matrix I I ℂ)
    (D : ∀ i j, HasDerivAt (fun t=>U t i j) (X i j) 0) : HasDerivAt U X 0 := by
  have H (i j : I) := (D i j).smul (hasDerivAt_const (0:ℝ) (Matrix.stdBasisMatrix i j (1:ℂ)))
  have K (i j : I) : HasDerivAt (fun t => U t i j • Matrix.stdBasisMatrix i j (1:ℂ))
      (X i j • Matrix.stdBasisMatrix i j (1:ℂ)) 0 := by simpa only [smul_zero,zero_add] using H i j
  have H' (i : I) := HasDerivAt.sum (u:=Finset.univ) (fun j _=>K i j)
  have H'' := HasDerivAt.sum (u:=Finset.univ) (fun i _=>H' i)
  simpa only [matrix_from_entries] using H''

variable {A : Type} [Fintype A] [DecidableEq A]
local notation "M" => Matrix A A ℂ
local notation "E" => M→ₗ[ℂ]M
local notation "C" => Matrix (A×A) (A×A) ℂ
local notation "J" => PPTChoi.choi

/-- Leibniz derivative of the actual fixed n-copy Choi product. -/
def trialPowerTangent (X D : C) : (n : ℕ)→trialMatrix A A n
  | 0 => 0
  | n+1 => fun p q =>
    D (p.1.1,p.2.1) (q.1.1,q.2.1)*trialPower X n (p.1.2,p.2.2) (q.1.2,q.2.2)+
    X (p.1.1,p.2.1) (q.1.1,q.2.1)*trialPowerTangent X D n (p.1.2,p.2.2) (q.1.2,q.2.2)

theorem trialPower_has_derivative (X : ℝ→C) (DX : C)
    (hX : HasDerivAt X DX 0) (n : ℕ) :
    HasDerivAt (fun t => trialPower (X t) n) (trialPowerTangent (X 0) DX n) 0 := by
  induction n with
  | zero =>
    change HasDerivAt (fun _ : ℝ=>(fun _ _=>1:trialMatrix A A 0)) 0 0
    exact hasDerivAt_const _ _
  | succ n ih =>
    apply matrix_derivative_of_entries
    intro p q
    have H1 := matrix_entry_derivative hX (p.1.1,p.2.1) (q.1.1,q.2.1)
    have H2 := matrix_entry_derivative ih (p.1.2,p.2.2) (q.1.2,q.2.2)
    exact H1.mul H2

theorem probeTensor_has_choiGenerator (U : ℝ→E) (G : E) (n : ℕ)
    (hU : HasChoiGenerator U G) :
    HasChoiGenerator (fun t=>probeTensorChannel (U t) n)
      (mapFromChoi (trialPowerTangent (J (U 0)) (J G) n)) := by
  unfold HasChoiGenerator
  simpa only [probeTensorChannel,choi_mapFromChoi] using
    trialPower_has_derivative (fun t=>J (U t)) (J G) hU n

theorem probeTensor_has_selfAdjoint_choiGenerator [Nonempty A] (U : ℝ→E) (G : E) (n : ℕ)
    (hD : HasChoiGenerator U G) (hU : ∀ t,HSSelfAdjoint (U t)) :
    ∃ H, HasChoiGenerator (fun t=>probeTensorChannel (U t) n) H ∧ HSSelfAdjoint H := by
  have Jg := probeTensor_has_choiGenerator U G n hD
  exact ⟨_,Jg,choiGenerator_selfAdjoint _ _ Jg (fun t=>probeTensorChannel_selfAdjoint _ (hU t) n)⟩

#print axioms probeTensor_has_selfAdjoint_choiGenerator
end
end LeanSuite.PPTSlot
