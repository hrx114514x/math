import Suite.PPTActivationSchmidtCone
import Suite.PPTActivationConverseNormalized
namespace PPTActivationSchmidt
open LeanSuite.PPTSlot
open PPTActivationFiniteGame (converse_slotEvaluation_smul)
open scoped Matrix ComplexOrder BigOperators
local notation "form" => LeanSuite.GlueV10.form
noncomputable section
set_option maxHeartbeats 2400000
variable {D I : Type} [Fintype D] [Fintype I] [DecidableEq D]

theorem quadSize_slotEvaluation (z : D→ℂ) : (slotEvaluation z z).re=quadSize z := by
  have e : form (1:Matrix D D ℂ) z z=slotEvaluation z z := by simp [LeanSuite.GlueV10.form,slotEvaluation,Matrix.one_mulVec]
  rw [←e,form_one_real,Complex.ofReal_re]

theorem slotEvaluation_sum_left (v : I→D→ℂ) (z : D→ℂ) :
    slotEvaluation (∑ i,v i) z=∑ i,slotEvaluation (v i) z := by
  simp only [slotEvaluation,dotProduct,Pi.star_apply,Finset.sum_apply,star_sum,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem quadSize_of_orthogonal_expansion (v : I→D→ℂ)
    (orth : ∀ i j,i≠j→slotEvaluation (v i) (v j)=0) :
    quadSize (∑ i,v i)=∑ i,quadSize (v i) := by
  classical
  rw [←quadSize_slotEvaluation,slotEvaluation_sum_left,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [slotEvaluation_sum,Finset.sum_eq_single i,quadSize_slotEvaluation]
  · intro j _ jn
    exact orth i j jn.symm
  · simp

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty B]

theorem orthogonal_Schmidt_expansion_is_atom (r k : ℕ) (rk : r≤k)
    (a : Fin r→A→ℂ) (b : Fin r→B→ℂ) (w : Fin r→ℝ)
    (w0 : ∀ i,0≤w i) (au : ∀ i,quadSize (a i)=1) (bu : ∀ i,quadSize (b i)=1)
    (orth : ∀ i j,i≠j→slotEvaluation (a i) (a j)=0) :
    SchmidtAtomsAtMost k (∑ i,((Real.sqrt (w i):ℝ):ℂ)•prodVec (a i) (b i)) := by
  let v (i : Fin r) := ((Real.sqrt (w i):ℝ):ℂ)•prodVec (a i) (b i)
  refine ⟨r,rk,a,b,w,w0,au,bu,rfl,?_⟩
  have pr (i j : Fin r) : slotEvaluation (prodVec (a i) (b i)) (prodVec (a j) (b j)) =
    slotEvaluation (a i) (a j)*slotEvaluation (b i) (b j) := quant_product_eval _ _ _ _
  have o (i j : Fin r) (d : i≠j) : slotEvaluation (v i) (v j)=0 := by
    change slotEvaluation (((Real.sqrt (w i):ℝ):ℂ)•prodVec (a i) (b i))
      (((Real.sqrt (w j):ℝ):ℂ)•prodVec (a j) (b j))=0
    rw [converse_slotEvaluation_smul]
    have eval (α : A×B→ℂ) (β : A×B→ℂ) (c : ℂ) :
        slotEvaluation α (c•β)=c*slotEvaluation α β := by
      change star α ⬝ᵥ (c•β)=_
      rw [dotProduct_smul,smul_eq_mul]
      rfl
    rw [eval,pr,orth i j d,zero_mul,mul_zero,mul_zero]
  change quadSize (∑ i,v i)=_
  rw [quadSize_of_orthogonal_expansion v o]
  apply Finset.sum_congr rfl
  intro i _
  change quadSize (((Real.sqrt (w i):ℝ):ℂ)•prodVec (a i) (b i))=_
  rw [quadSize_real_smul,Real.sq_sqrt (w0 i)]
  have u : quadSize (prodVec (a i) (b i))=1 := by
    rw [←quadSize_slotEvaluation,pr]
    have aa : slotEvaluation (a i) (a i)=1 := by
      rw [←show form (1:Matrix A A ℂ) (a i) (a i)=slotEvaluation (a i) (a i) by
        simp [LeanSuite.GlueV10.form,slotEvaluation,Matrix.one_mulVec],form_one_real,au,Complex.ofReal_one]
    have bb : slotEvaluation (b i) (b i)=1 := by
      rw [←show form (1:Matrix B B ℂ) (b i) (b i)=slotEvaluation (b i) (b i) by
        simp [LeanSuite.GlueV10.form,slotEvaluation,Matrix.one_mulVec],form_one_real,bu,Complex.ofReal_one]
    rw [aa,bb,one_mul,Complex.one_re]
  rw [u,mul_one]

#print axioms orthogonal_Schmidt_expansion_is_atom
end
end PPTActivationSchmidt
