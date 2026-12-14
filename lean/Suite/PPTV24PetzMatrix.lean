import Suite.PPTV24RelativeModularMatrix
import Suite.PPTV24PetzLiftTrace
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
open LeanSuite.GlueV10 (marginalL)
noncomputable section
variable {R A : Type} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]
local notation "M" => Matrix R R ℂ
local notation "H" => Matrix (R×A) (R×A) ℂ
local notation "Q" => (Matrix ((R×A)×(R×A)) (R×R) ℂ)

def petzLiftLinear (N : M) (S : H) : M→ₗ[ℂ]H where
  toFun := petzLiftMat N S
  map_add' X Y := by
    simp [petzLiftMat,liftReference,Matrix.add_mul,Matrix.add_kronecker]
  map_smul' c X := by
    simp [petzLiftMat,liftReference,Matrix.smul_mul,Matrix.smul_kronecker]

def hsRectMatrix (L : M→ₗ[ℂ]H) : Q :=
  fun p q => L (Matrix.stdBasisMatrix q.1 q.2 1) p.1 p.2

theorem hsRectMatrix_apply (L : M→ₗ[ℂ]H) (X : M) :
    hsRectMatrix L*ᵥhsVector X=hsVector (L X) := by
  nth_rw 2 [Matrix.matrix_eq_sum_stdBasisMatrix X]
  ext p
  simp only [hsRectMatrix,hsVector,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have e : Matrix.stdBasisMatrix i j (X i j)=X i j•Matrix.stdBasisMatrix i j (1:ℂ) := by
    ext a b
    simp only [Matrix.stdBasisMatrix,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
    split_ifs <;> simp_all
  rw [e,map_smul]
  simp [Matrix.smul_apply,mul_comm]

theorem hsVector_unit (i j : R) :
    hsVector (Matrix.stdBasisMatrix i j (1:ℂ))=Pi.single (i,j) 1 := by
  ext p
  simp [hsVector,Matrix.stdBasisMatrix,Pi.single_apply,Prod.ext_iff,and_comm,eq_comm]

theorem mixed_hs_compression {B C : Type} [Fintype B] [Fintype C]
    (V : Matrix B C ℂ) (D : Matrix B B ℂ) (x y : C→ℂ) :
    star x ⬝ᵥ ((Vᴴ*D*V)*ᵥy)=star (V*ᵥx) ⬝ᵥ (D*ᵥ(V*ᵥy)) := by
  simp only [Matrix.star_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,Matrix.mulVec_mulVec,Matrix.mul_assoc]

theorem hs_expose_entry (X : Matrix (R×R) (R×R) ℂ) (i j : R×R) :
    star (hsVector (Matrix.stdBasisMatrix i.1 i.2 (1:ℂ))) ⬝ᵥ
      (X*ᵥhsVector (Matrix.stdBasisMatrix j.1 j.2 (1:ℂ)))=X i j := by
  rw [hsVector_unit,hsVector_unit]
  simp [Matrix.mulVec_single_one,←Pi.single_star,single_dotProduct]

theorem petz_isometry_matrix (ρ S : H) (N : M)
    (hs : S.IsHermitian) (ss : S*S=ρ) (hn : N.IsHermitian)
    (hnr : N*marginalL ρ*N=1) :
    (hsRectMatrix (petzLiftLinear N S))ᴴ*hsRectMatrix (petzLiftLinear N S)=1 := by
  ext i j
  let K := hsRectMatrix (petzLiftLinear N S)
  let X := Matrix.stdBasisMatrix i.1 i.2 (1:ℂ)
  let Y := Matrix.stdBasisMatrix j.1 j.2 (1:ℂ)
  change (Kᴴ*K) i j=(1:Matrix (R×R) (R×R) ℂ) i j
  rw [←hs_expose_entry (Kᴴ*K) i j,←hs_expose_entry (1:Matrix (R×R) (R×R) ℂ) i j]
  rw [show Kᴴ*K=Kᴴ*(1:Matrix ((R×A)×(R×A)) ((R×A)×(R×A)) ℂ)*K by rw [Matrix.mul_one],mixed_hs_compression,
    Matrix.one_mulVec,Matrix.one_mulVec,hsRectMatrix_apply,hsRectMatrix_apply,hsVector_trace,hsVector_trace]
  exact petz_lift_trace_isometry ρ S N hs ss hn hnr X Y

theorem petz_modular_matrix (ρ σ S : H) (N : M)
    (hs : S.IsHermitian) (hρ : S*ρ⁻¹*S=1) (hn : N.IsHermitian)
    (nn : N*N=(marginalL ρ)⁻¹) :
    (hsRectMatrix (petzLiftLinear N S))ᴴ*relativeModularMatrix ρ σ*hsRectMatrix (petzLiftLinear N S)=
      relativeModularMatrix (marginalL ρ) (marginalL σ) := by
  ext i j
  let K := hsRectMatrix (petzLiftLinear N S)
  let X := Matrix.stdBasisMatrix i.1 i.2 (1:ℂ)
  let Y := Matrix.stdBasisMatrix j.1 j.2 (1:ℂ)
  change (Kᴴ*relativeModularMatrix ρ σ*K) i j=_
  rw [←hs_expose_entry (Kᴴ*relativeModularMatrix ρ σ*K) i j,
    ←hs_expose_entry (relativeModularMatrix (marginalL ρ) (marginalL σ)) i j,
    mixed_hs_compression,hsRectMatrix_apply,hsRectMatrix_apply,
    relativeModular_action,relativeModular_action,hsVector_trace,hsVector_trace]
  have h := petz_lift_modular_trace ρ σ S N hs hρ hn X Y
  rwa [nn] at h

#print axioms petz_isometry_matrix
#print axioms petz_modular_matrix
end
end LeanSuite.PPTSlot
