import Suite.PPTChoi
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Complex.Order

open scoped Matrix BigOperators ComplexOrder
namespace PPTActivationOuter

variable {I A K : Type*} [DecidableEq I] [Fintype I] [Fintype A] [Fintype K]

/-- The outer map specified on matrix units in the composition principle,
with the Gram coefficient from the two real label vectors encoded in ℂ. -/
noncomputable def coeff (u : I → K → ℂ) (i j : I) : ℂ :=
  ∑ t : K, star (u i t) * u j t

def coord (i j : I) : Matrix I I ℂ →ₗ[ℂ] ℂ where
  toFun X := X i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coord_apply (i j : I) (X : Matrix I I ℂ) : coord i j X = X i j := rfl

noncomputable def outerMap (u : I → K → ℂ) (P : I → Matrix A A ℂ) :
    Matrix I I ℂ →ₗ[ℂ] Matrix A A ℂ :=
  ∑ i, ∑ j, (coord i j).smulRight (coeff u i j • (P i * P j))

omit [Fintype I] [DecidableEq I] in
private theorem herm_entry {P : Matrix A A ℂ} (h : P.IsHermitian) (i j : A) :
    star (P j i) = P i j :=
  congr_fun (congr_fun h i) j

def inputPT (M : Matrix (I × A) (I × A) ℂ) : Matrix (I × A) (I × A) ℂ :=
  Matrix.of fun x y => M (y.1,x.2) (x.1,y.2)

def outputPT (M : Matrix (I × A) (I × A) ℂ) : Matrix (I × A) (I × A) ℂ :=
  Matrix.of fun x y => M (x.1,y.2) (y.1,x.2)

theorem choi_entry (u : I → K → ℂ) (P : I → Matrix A A ℂ) (i j : I) (a b : A) :
    PPTChoi.choi (outerMap u P) (i,a) (j,b) =
      coeff u i j * (P i * P j) a b := by
  classical
  simp only [PPTChoi.choi, outerMap, LinearMap.sum_apply, Matrix.sum_apply,
    LinearMap.smulRight_apply, coord_apply,
    Matrix.stdBasisMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single i]
  · simp [Finset.sum_ite_eq']
  · intro i' _ hi'
    simp [Ne.symm hi']
  · simp

/-- The actual Choi matrix is a Gram matrix, and input partial transposition
fixes it by the weighted commutation condition. The real-coefficient
hypothesis is exactly what the label vectors of the manuscript satisfy. -/
theorem outer_choi_ppt (u : I → K → ℂ) (P : I → Matrix A A ℂ)
    (herm : ∀ i, (P i).IsHermitian)
    (real_u : ∀ i t, star (u i t) = u i t)
    (comm : ∀ i j, coeff u i j ≠ 0 → P i * P j = P j * P i) :
    let J := PPTChoi.choi (outerMap u P)
    J.PosSemidef ∧ inputPT J = J ∧ (inputPT J).PosSemidef ∧ (outputPT J).PosSemidef := by
  classical
  dsimp
  let G : Matrix (K × A) (I × A) ℂ := Matrix.of fun x y => u y.1 x.1 * P y.1 x.2 y.2
  have hGram : PPTChoi.choi (outerMap u P) = Gᴴ * G := by
    ext ⟨i,a⟩ ⟨j,b⟩
    rw [choi_entry]
    simp only [coeff, Matrix.mul_apply, Finset.sum_mul_sum, Fintype.sum_prod_type,
      Matrix.conjTranspose_apply, G, Matrix.of_apply, star_mul, herm_entry (herm i)]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hpos : (PPTChoi.choi (outerMap u P)).PosSemidef := by
    rw [hGram]
    exact Matrix.posSemidef_conjTranspose_mul_self G
  have hsymm (i j : I) : coeff u j i = coeff u i j := by
    simp_rw [coeff, real_u, mul_comm (u j _)]
  have hpt : inputPT (PPTChoi.choi (outerMap u P)) = PPTChoi.choi (outerMap u P) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    simp only [inputPT, Matrix.of_apply, choi_entry]
    rw [hsymm]
    by_cases hC : coeff u i j = 0
    · simp [hC]
    · rw [comm i j hC]
  refine ⟨hpos,hpt,?_,?_⟩
  · rw [hpt]; exact hpos
  · have he : outputPT (PPTChoi.choi (outerMap u P)) =
        (inputPT (PPTChoi.choi (outerMap u P)))ᵀ := by
          ext ⟨i,a⟩ ⟨j,b⟩
          rfl
    rw [he,hpt]
    exact hpos.transpose

#print axioms outer_choi_ppt
end PPTActivationOuter
