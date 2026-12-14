import Suite.PPTV15TwoSlotMarginal
import Suite.PPTV15TensorPSD

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {R A B : Type} [Fintype R] [Fintype A] [Fintype B]
variable [DecidableEq R] [DecidableEq A] [DecidableEq B]
local notation "form" => LeanSuite.GlueV10.form

theorem product_nonexceptional_bound (f : R→ℝ) (r s : R) (hrs : r≠s)
    (hn : ∀ j, 0≤f j) (h : ∀ j, j≠r → j≠s → f j≤1) :
    (∏ j,f j)≤f r*f s := by
  classical
  let S := (Finset.univ.erase r).erase s
  have hS (j : R) (hj : j∈S) : j≠r ∧ j≠s := by
    obtain ⟨hj',hS⟩ := Finset.mem_erase.mp hj
    exact ⟨(Finset.mem_erase.mp hS).1,hj'⟩
  have hprod : (∏ j∈S,f j)≤1 := Finset.prod_le_one (fun j _ => hn j)
    (fun j hj => h j (hS j hj).1 (hS j hj).2)
  have hs : s∈Finset.univ.erase r := Finset.mem_erase.mpr ⟨hrs.symm,Finset.mem_univ _⟩
  have e : (∏ j∈S,f j)*f s*f r=∏ j,f j := by
    unfold S
    rw [Finset.prod_erase_mul _ _ hs,Finset.prod_erase_mul _ _ (Finset.mem_univ _)]
  rw [← e]
  calc
    _ ≤ (1:ℝ)*f s*f r := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hprod (hn s)) (hn r)
    _ = _ := by ring

def tensorProductVec_regroup_factor (a : R→A→ℂ) (b : R→B→ℂ) :
    ((R→A)×(R→B))→ℂ :=
  fun p => (tensorProductVec a) p.1 * (tensorProductVec b) p.2

theorem partyTensorPower_product_form (X : R→Matrix (A×B) (A×B) ℂ)
    (a : R→A→ℂ) (b : R→B→ℂ) :
    form (partyTensorPower X) (tensorProductVec_regroup_factor a b)
      (tensorProductVec_regroup_factor a b) =
      ∏ r, form (X r) (fun ij => a r ij.1*b r ij.2) (fun ij => a r ij.1*b r ij.2) := by
  let e : ((R→A)×(R→B)) ≃ (R→A×B) :=
    { toFun := fun p r => (p.1 r,p.2 r)
      invFun := fun z => (fun r => (z r).1, fun r => (z r).2)
      left_inv := fun _ => rfl
      right_inv := fun z => funext (fun _ => rfl) }
  let v : R→A×B→ℂ := fun r ij => a r ij.1*b r ij.2
  have e1 : ∀ p : (R→A)×(R→B),
      tensorProductVec_regroup_factor a b p=tensorProductVec v (e p) := by
    intro p
    simp only [tensorProductVec_regroup_factor,tensorProductVec,v,← Finset.prod_mul_distrib]
    rfl
  have e2 : ∀ p q : (R→A)×(R→B),
      partyTensorPower X p q=tensorProductMatrix X (e p) (e q) := by
    intro p q
    rfl
  rw [← tensorProductMatrix_form X v v]
  simp only [LeanSuite.GlueV10.form,Matrix.mulVec,dotProduct,Pi.star_apply,e1,e2]
  apply Fintype.sum_equiv e
  intro p
  congr 1
  apply Fintype.sum_equiv e
  intro q
  rfl

/-- Ordinary-pair simple-word exponent: one designated slot has the
old t^N error, only one other slot can cost t⁻¹, and every untouched
slot costs at most one. -/
theorem ordinary_product_word_cost (X : R→Matrix (A×B) (A×B) ℂ)
    (a : R→A→ℂ) (b : R→B→ℂ) (r s : R) (hrs : r≠s)
    (t C₀ C₁ : ℝ) (N : ℕ) (ht : 0<t) (hC₀ : 0≤C₀)
    (hn : ∀ j, 0≤form (X j) (fun ij => a j ij.1*b j ij.2) (fun ij => a j ij.1*b j ij.2))
    (h0 : (form (X r) (fun ij => a r ij.1*b r ij.2) (fun ij => a r ij.1*b r ij.2)).re ≤ C₀*t^N)
    (h1 : (form (X s) (fun ij => a s ij.1*b s ij.2) (fun ij => a s ij.1*b s ij.2)).re ≤ C₁/t)
    (h : ∀ j, j≠r → j≠s →
      (form (X j) (fun ij => a j ij.1*b j ij.2) (fun ij => a j ij.1*b j ij.2)).re ≤ 1) :
    (form (partyTensorPower X) (tensorProductVec_regroup_factor a b)
      (tensorProductVec_regroup_factor a b)).re ≤ (C₀*C₁)*(t^N/t) := by
  rw [partyTensorPower_product_form]
  let z (j : R) := form (X j) (fun ij => a j ij.1*b j ij.2) (fun ij => a j ij.1*b j ij.2)
  change (∏ j, z j).re ≤ _
  have ez (j : R) : ((z j).re:ℂ)=z j := by
    apply Complex.ext <;> simp [z,(Complex.nonneg_iff.mp (hn j)).2]
  conv_lhs =>
    arg 1
    arg 2
    intro j
    rw [← ez j]
  rw [← Complex.ofReal_prod,Complex.ofReal_re]
  calc
    _ ≤ (z r).re*(z s).re := product_nonexceptional_bound (fun j => (z j).re) r s hrs
      (fun j => (Complex.nonneg_iff.mp (hn j)).1) h
    _ ≤ (C₀*t^N)*(C₁/t) := mul_le_mul h0 h1 ((Complex.nonneg_iff.mp (hn s)).1) (by positivity)
    _ = _ := by ring

#print axioms partyTensorPower_product_form
#print axioms ordinary_product_word_cost
end
end LeanSuite.PPTSlot
