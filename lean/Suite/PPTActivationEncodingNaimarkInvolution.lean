import Suite.PPTActivationEffects
import Suite.PPTActivationFiniteGame
namespace PPTActivationEncoding
open PPTActivationEffects
open scoped Matrix ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 1800000
variable {A D : Type} [Fintype A] [Fintype D] [DecidableEq A] [DecidableEq D]

def naimarkUnitaryMatrix (V : Matrix D A ℂ) : Matrix (A⊕D) (A⊕D) ℂ :=
  Matrix.fromBlocks 0 Vᴴ V (1-V*Vᴴ)

theorem naimarkUnitaryMatrix_hermitian (V : Matrix D A ℂ) :
    (naimarkUnitaryMatrix V).IsHermitian := by
  change (naimarkUnitaryMatrix V)ᴴ=naimarkUnitaryMatrix V
  simp [naimarkUnitaryMatrix, Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul]

theorem naimarkUnitaryMatrix_sq (V : Matrix D A ℂ) (hV : Vᴴ*V=1) :
    naimarkUnitaryMatrix V*naimarkUnitaryMatrix V=1 := by
  have rr : (V*Vᴴ)*(V*Vᴴ)=V*Vᴴ := by
    rw [Matrix.mul_assoc V Vᴴ,←Matrix.mul_assoc Vᴴ V Vᴴ,hV,Matrix.one_mul]
  have left : Vᴴ*(1-V*Vᴴ)=0 := by
    rw [Matrix.mul_sub,Matrix.mul_one,←Matrix.mul_assoc,hV,Matrix.one_mul,sub_self]
  have right : (1-V*Vᴴ)*V=0 := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hV,Matrix.mul_one,sub_self]
  have diag : V*Vᴴ+(1-V*Vᴴ)*(1-V*Vᴴ)=1 := by
    rw [sub_mul,Matrix.one_mul, Matrix.mul_sub,Matrix.mul_one,rr,sub_self,sub_zero]
    exact add_sub_cancel _ _
  simp only [naimarkUnitaryMatrix,Matrix.fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,
    zero_add,add_zero,hV,left,right,diag,Matrix.fromBlocks_one]

theorem naimarkUnitaryMatrix_compression
    (V : Matrix D A ℂ) (L : Matrix A A ℂ) (R : Matrix D D ℂ) :
    (naimarkUnitaryMatrix V*Matrix.fromBlocks L 0 0 R*naimarkUnitaryMatrix V).toBlocks₁₁=
      Vᴴ*R*V := by
  simp [naimarkUnitaryMatrix,Matrix.fromBlocks_multiply]

#print axioms naimarkUnitaryMatrix_sq
#print axioms naimarkUnitaryMatrix_compression
end
end PPTActivationEncoding
