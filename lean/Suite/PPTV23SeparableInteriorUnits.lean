import Suite.PPTV23PositiveOpen

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A]
local notation "M" => Matrix A A ℂ

def matrixHermReal (X : M) : M := (1/2:ℂ)•(X+Xᴴ)
def matrixHermImag (X : M) : M := (-Complex.I/2)•(X-Xᴴ)

theorem entryMass_smul_exact (z : ℂ) (X : M) : entryMass (z•X)=‖z‖*entryMass X := by
  simp [entryMass,Matrix.smul_apply,smul_eq_mul,norm_mul,Finset.mul_sum]

theorem entryMass_add_le_local (X Y : M) : entryMass (X+Y)≤entryMass X+entryMass Y := by
  simp only [entryMass,Matrix.add_apply,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => norm_add_le _ _))

theorem entryMass_conjTranspose_exact (X : M) : entryMass Xᴴ=entryMass X := by
  simp only [entryMass,Matrix.conjTranspose_apply,norm_star]
  exact Finset.sum_comm

theorem entryMass_neg_exact (X : M) : entryMass (-X)=entryMass X := by simp [entryMass]

theorem entryMass_matrixUnit (i j : A) : entryMass (Matrix.stdBasisMatrix i j (1:ℂ))=1 := by
  simp [entryMass,Matrix.stdBasisMatrix,ite_and,apply_ite Norm.norm]

theorem matrixHermReal_herm (X : M) : (matrixHermReal X).IsHermitian := by
  unfold matrixHermReal Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_add,Matrix.conjTranspose_conjTranspose,add_comm Xᴴ X]
  simp

theorem matrixHermImag_herm (X : M) : (matrixHermImag X).IsHermitian := by
  unfold matrixHermImag Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,Matrix.conjTranspose_conjTranspose]
  rw [show Xᴴ-X=-(X-Xᴴ) by abel,smul_neg,← neg_smul]
  congr 1
  simp [Complex.star_def,neg_div]

theorem matrixHermReal_mass (X : M) : entryMass (matrixHermReal X)≤entryMass X := by
  unfold matrixHermReal
  rw [entryMass_smul_exact,norm_div,norm_one,show ‖(2:ℂ)‖=2 by norm_num]
  have h := entryMass_add_le_local X Xᴴ
  rw [entryMass_conjTranspose_exact] at h
  linarith

theorem matrixHermImag_mass (X : M) : entryMass (matrixHermImag X)≤entryMass X := by
  unfold matrixHermImag
  rw [entryMass_smul_exact,norm_div,norm_neg,Complex.norm_I,show ‖(2:ℂ)‖=2 by norm_num]
  have h := entryMass_add_le_local X (-Xᴴ)
  rw [entryMass_neg_exact,entryMass_conjTranspose_exact,← sub_eq_add_neg] at h
  linarith

theorem matrixHerm_parts (X : M) : matrixHermReal X+Complex.I•matrixHermImag X=X := by
  unfold matrixHermReal matrixHermImag
  rw [smul_smul,show Complex.I*(-Complex.I/2)=1/2 by
    calc _ = -(Complex.I*Complex.I)/2 := by ring
         _ = _ := by rw [Complex.I_mul_I]; norm_num]
  module

theorem matrixHermReal_of_herm (X : M) (h : X.IsHermitian) : matrixHermReal X=X := by
  unfold matrixHermReal
  rw [show Xᴴ=X from h]
  module

#print axioms matrixHermImag_mass
end
end LeanSuite.PPTSlot
