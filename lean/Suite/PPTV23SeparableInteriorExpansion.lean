import Suite.PPTV23SeparableInteriorUnits
import Suite.PPTV23SeparableInteriorProducts

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
local notation "K" => (A×B)
local notation "M" => Matrix K K ℂ

theorem matrixHermReal_cProd (z : ℂ) (E : Matrix A A ℂ) (F : Matrix B B ℂ) :
    matrixHermReal (z•(E⊗ₖF)) =
      (z.re:ℂ)•(matrixHermReal E⊗ₖmatrixHermReal F) +
      (-(z.re:ℂ))•(matrixHermImag E⊗ₖmatrixHermImag F) +
      (-(z.im:ℂ))•(matrixHermReal E⊗ₖmatrixHermImag F) +
      (-(z.im:ℂ))•(matrixHermImag E⊗ₖmatrixHermReal F) := by
  ext p q
  simp only [matrixHermReal,matrixHermImag,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,
    Matrix.kroneckerMap_apply,Matrix.conjTranspose_apply,smul_eq_mul,Complex.real_smul,star_mul']
  let a : ℂ := z.re
  let b : ℂ := z.im
  have za : a+b*Complex.I=z := Complex.re_add_im z
  have zb : star z=a-b*Complex.I := by
    rw [← za,star_add,star_mul']
    simp [a,b,Complex.star_def,sub_eq_add_neg]
  change (1/2:ℂ)*(z*(E p.1 q.1*F p.2 q.2)+star z*(star (E q.1 p.1)*star (F q.2 p.2)))= _
  conv_lhs => rw [zb,← za]
  try simp only [Complex.ofReal_neg]
  change _=
    a*((1/2:ℂ)*(E p.1 q.1+star (E q.1 p.1))*((1/2:ℂ)*(F p.2 q.2+star (F q.2 p.2))))+
    (-a)*((-Complex.I/2)*(E p.1 q.1-star (E q.1 p.1))*((-Complex.I/2)*(F p.2 q.2-star (F q.2 p.2))))+
    (-b)*((1/2:ℂ)*(E p.1 q.1+star (E q.1 p.1))*((-Complex.I/2)*(F p.2 q.2-star (F q.2 p.2))))+
    (-b)*((-Complex.I/2)*(E p.1 q.1-star (E q.1 p.1))*((1/2:ℂ)*(F p.2 q.2+star (F q.2 p.2))))
  ring_nf
  simp [pow_succ,Complex.I_mul_I]
  ring

theorem matrixHermReal_sum {I : Type} (s : Finset I) (X : I→M) :
    matrixHermReal (∑ j∈s,X j)=∑ j∈s,matrixHermReal (X j) := by
  simp [matrixHermReal,Matrix.conjTranspose_sum,← Finset.smul_sum,Finset.sum_add_distrib]

theorem ordinary_units_expand_product (X : M) :
    X = ∑ pq : K×K,(X pq.1 pq.2)•
      (Matrix.stdBasisMatrix pq.1.1 pq.2.1 (1:ℂ)⊗ₖMatrix.stdBasisMatrix pq.1.2 pq.2.2 (1:ℂ)) := by
  ext p q
  simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.kroneckerMap_apply,Matrix.stdBasisMatrix,Matrix.of_apply,smul_eq_mul]
  rw [Finset.sum_eq_single (p,q)]
  · simp
  · rintro ⟨r,s⟩ _ ne
    by_cases h : r.1=p.1 ∧ s.1=q.1
    · have nh : ¬(r.2=p.2 ∧ s.2=q.2) := by
        intro e
        exact ne (Prod.ext (Prod.ext h.1 e.1) (Prod.ext h.2 e.2))
      simpa only [if_neg nh,mul_zero]
    · simp [h]
  · simp

#print axioms matrixHermReal_cProd
end
end LeanSuite.PPTSlot
