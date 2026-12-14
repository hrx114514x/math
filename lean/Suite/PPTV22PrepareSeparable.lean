import Suite.PPTV15MeasurePrepare
import Suite.PPTV15SeparableConeAlgebra

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem psd_kronecker_productSeparable (X : Matrix A A ℂ) (Y : Matrix B B ℂ)
    (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    productSeparable (X ⊗ₖ Y) := by
  let EX := hx.sqrt
  let EY := hy.sqrt
  have ex : EXᴴ*EX=X := by
    rw [(show EXᴴ=EX from hx.posSemidef_sqrt.isHermitian)]
    exact hx.sqrt_mul_self
  have ey : EYᴴ*EY=Y := by
    rw [(show EYᴴ=EY from hy.posSemidef_sqrt.isHermitian)]
    exact hy.sqrt_mul_self
  let a (i : A×B) (j : A) := star (EX i.1 j)
  let b (i : A×B) (j : B) := star (EY i.2 j)
  have hh := productSeparable_of_finite_sum a b (fun _ => (1:ℝ)) (fun _ => zero_le_one' ℝ)
  have ee : (∑ k, ((1:ℝ):ℂ) • pairOuter (prodVec (a k) (b k)) (prodVec (a k) (b k))) =
      X ⊗ₖ Y := by
    rw [← ex,← ey]
    ext p q
    simp only [Matrix.sum_apply,Matrix.smul_apply,Complex.ofReal_one,one_smul,pairOuter,prodVec,a,b,
      star_mul',star_star,Matrix.kroneckerMap_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Finset.sum_mul,Finset.mul_sum,Fintype.sum_prod_type]
    rw [Finset.sum_comm (s := (Finset.univ : Finset B))]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [ee] at hh
  exact hh

theorem actual_prepareMap_separable (D : Matrix A A ℂ) (E : Matrix B B ℂ)
    (hd : D.PosSemidef) (he : E.PosSemidef) (sym : Dᵀ=D) :
    productSeparable (PPTChoi.choi (prepareMap D E)) := by
  rw [prepareMap_choi,sym]
  exact psd_kronecker_productSeparable D E hd he

#print axioms actual_prepareMap_separable
end
end LeanSuite.PPTSlot
