import Suite.PPTV23PositiveOpen
import Suite.PPTV22PrepareSeparable

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
variable {A B I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype I]
local notation "M" => Matrix (A×B) (A×B) ℂ

theorem unit_sub_psd_of_entryMass {C : Type} [Fintype C] [DecidableEq C] (X : Matrix C C ℂ)
    (h : X.IsHermitian) (b : entryMass X≤1) : (1-X).PosSemidef := by
  simpa using real_smul_proj_dominates (1:Matrix C C ℂ) X Matrix.isHermitian_one (one_mul 1)
    h (by simp) 1 b

theorem unit_add_psd_of_entryMass {C : Type} [Fintype C] [DecidableEq C] (X : Matrix C C ℂ)
    (h : X.IsHermitian) (b : entryMass X≤1) : (1+X).PosSemidef := by
  have e : entryMass (-X)=entryMass X := by simp [entryMass]
  simpa using unit_sub_psd_of_entryMass (-X) h.neg (e.symm ▸ b)

theorem unit_add_hermitian_product_separable (X : Matrix A A ℂ) (Y : Matrix B B ℂ)
    (hx : X.IsHermitian) (hy : Y.IsHermitian) (bx : entryMass X≤1) (by' : entryMass Y≤1) :
    productSeparable ((1:M)+X⊗ₖY) := by
  have hp := psd_kronecker_productSeparable (1+X) (1+Y)
    (unit_add_psd_of_entryMass X hx bx) (unit_add_psd_of_entryMass Y hy by')
  have hm := psd_kronecker_productSeparable (1-X) (1-Y)
    (unit_sub_psd_of_entryMass X hx bx) (unit_sub_psd_of_entryMass Y hy by')
  have z := productSeparable_nonneg_smul _ (productSeparable_add _ _ hp hm) (1/2) (by norm_num)
  convert z using 1
  ext p q
  simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul,Matrix.kroneckerMap_apply,Matrix.add_apply,Matrix.sub_apply]
  have e : (1:M) p q = (1:Matrix A A ℂ) p.1 q.1 * (1:Matrix B B ℂ) p.2 q.2 :=
    congrFun (congrFun (Matrix.one_kronecker_one : (1:Matrix A A ℂ)⊗ₖ(1:Matrix B B ℂ)=1).symm p) q
  rw [e]
  push_cast
  ring

theorem unit_sub_hermitian_product_separable (X : Matrix A A ℂ) (Y : Matrix B B ℂ)
    (hx : X.IsHermitian) (hy : Y.IsHermitian) (bx : entryMass X≤1) (by' : entryMass Y≤1) :
    productSeparable ((1:M)-X⊗ₖY) := by
  have e : entryMass (-Y)=entryMass Y := by simp [entryMass]
  convert unit_add_hermitian_product_separable X (-Y) hx hy.neg bx (e.symm ▸ by') using 1
  ext p q
  simp [Matrix.kronecker_apply,sub_eq_add_neg]

theorem signed_product_expansion_separable (X : I→Matrix A A ℂ) (Y : I→Matrix B B ℂ) (w : I→ℝ)
    (hx : ∀ j,(X j).IsHermitian) (hy : ∀ j,(Y j).IsHermitian)
    (bx : ∀ j,entryMass (X j)≤1) (by' : ∀ j,entryMass (Y j)≤1)
    (b : ∑ j,|w j|≤1) :
    productSeparable ((1:M)+∑ j,(w j:ℂ)•(X j⊗ₖY j)) := by
  have hh (j : I) : productSeparable
      (((|w j|:ℝ):ℂ)•(1:M)+(w j:ℂ)•(X j⊗ₖY j)) := by
    by_cases h : 0≤w j
    · rw [abs_of_nonneg h,← smul_add]
      exact productSeparable_nonneg_smul _ (unit_add_hermitian_product_separable _ _ (hx j) (hy j) (bx j) (by' j)) _ h
    · have h' := le_of_lt (lt_of_not_ge h)
      rw [abs_of_nonpos h']
      have H := productSeparable_nonneg_smul _ (unit_sub_hermitian_product_separable _ _ (hx j) (hy j) (bx j) (by' j))
        (-w j) (by linarith)
      convert H using 1
      push_cast
      module
  have p := productSeparable_sum_finite Finset.univ (fun j =>
    ((|w j|:ℝ):ℂ)•(1:M)+(w j:ℂ)•(X j⊗ₖY j)) (fun j _ => hh j)
  have z := psd_kronecker_productSeparable (1:Matrix A A ℂ) (1:Matrix B B ℂ)
    Matrix.PosSemidef.one Matrix.PosSemidef.one
  rw [Matrix.one_kronecker_one] at z
  have tail := productSeparable_nonneg_smul _ z (1-∑ j,|w j|) (sub_nonneg.mpr b)
  convert productSeparable_add _ _ tail p using 1
  simp only [Finset.sum_add_distrib,← Finset.sum_smul,← Complex.ofReal_sum,Complex.ofReal_sub,Complex.ofReal_one]
  module

#print axioms signed_product_expansion_separable
end
end LeanSuite.PPTSlot
