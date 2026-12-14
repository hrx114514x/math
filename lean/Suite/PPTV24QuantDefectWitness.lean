import Suite.PPTV15MatrixWitness
import Suite.PPTV24QuantLocalSwitchGram
import Suite.PPTV24MatchedReferenceUmegaki
import Suite.PPTV24ProbeTraceDual
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder Kronecker
open LeanSuite.GlueV10 (form marginalL)
noncomputable section
variable {A B Q I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype Q] [Fintype I] [Nonempty B]
local notation "M" => Matrix (A×B) (A×B) ℂ

theorem quant_product_eval (a a' : A→ℂ) (b b' : B→ℂ) :
    slotEvaluation (prodVec a b) (prodVec a' b')=
      slotEvaluation a a'*slotEvaluation b b' := by
  unfold slotEvaluation dotProduct
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [prodVec,Pi.star_apply,star_mul']
  ring

theorem quant_eval_conj {D : Type} [Fintype D] (a b : D→ℂ) :
    slotEvaluation a b=star (slotEvaluation b a) := by
  simp only [slotEvaluation,dotProduct,star_sum,Pi.star_apply,star_mul',star_star]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]

theorem quant_projection_active_inner (P : Matrix B B ℂ) (ph : P.IsHermitian) (pp : P*P=P)
    (b : B→ℂ) (pb : P*ᵥb≠0) : slotEvaluation (P*ᵥb) b≠0 := by
  have f := projection_form_quadSize P ph pp b
  have c : slotEvaluation (P*ᵥb) b=star (form P b b) := by
    exact quant_eval_conj _ _
  rw [c,f]
  simp only [Complex.star_def,Complex.conj_ofReal,Complex.ofReal_eq_zero]
  exact_mod_cast (quadSize_pos_of_ne_zero _ pb).ne'

theorem quant_separable_anchor_test_defect (R : M) (p : R.PosSemidef)
    (u : Q→I→A→ℂ) (P : Q→I→Matrix B B ℂ) (x : A→ℂ)
    (ph : ∀ q i,(P q i).IsHermitian) (pi : ∀ q i,P q i*P q i=P q i)
    (zeros : ∀ q i b,R*ᵥprodVec (u q i) (P q i*ᵥb)=0)
    (active : ∀ b : B→ℂ,b≠0 → ∃ q,∀ i,P q i*ᵥb≠0)
    (sep : productSeparable R) :
    (form (marginalL R) x x).re≤
      ∑ q,(form (marginalL R) (x-∑ i,u q i) (x-∑ i,u q i)).re := by
  classical
  obtain ⟨n,a,b,w,w0,e⟩ := sep
  let z (k : Fin n) := prodVec (a k) (b k)
  let F (c : A→ℂ) (k : Fin n) := w k*(‖slotEvaluation c (a k)‖^2*quadSize (b k))
  have F0 (c : A→ℂ) (k : Fin n) : 0≤F c k :=
    mul_nonneg (w0 k) (mul_nonneg (sq_nonneg _) (quadSize_nonneg _))
  have diag (c : A→ℂ) :
      (form (marginalL R) c c).re=∑ k,F c k := by
    rw [←probe_trace_outer,Matrix.trace_mul_comm,←matched_reference_trace_pullback]
    conv_lhs => rw [e]
    simp only [Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,Complex.re_sum,
      smul_eq_mul,trace_product_rankOne,kronecker_product_form,form_one_real,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,F,slotEvaluation]
    apply Finset.sum_congr rfl
    intro k _
    rw [pairOuter_form]
    change w k*(((star (a k) ⬝ᵥ c)*star (star (a k) ⬝ᵥ c)).re*quadSize (b k))=_
    rw [show star (a k) ⬝ᵥ c=star (star c ⬝ᵥ a k) by exact quant_eval_conj _ _]
    simp [Complex.mul_conj,Complex.sq_norm,mul_comm]
  simp only [diag]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro k _
  by_cases wk : w k=0
  · simp [F,wk]
  by_cases bk : b k=0
  · simp [F,bk,quadSize]
  obtain ⟨q,hq⟩ := active (b k) bk
  have zz (i : I) : slotEvaluation (u q i) (a k)=0 := by
    let t := prodVec (u q i) (P q i*ᵥb k)
    have r : form R t t=0 := by
      change star t ⬝ᵥ (R*ᵥt)=0
      rw [zeros]
      simp
    conv_lhs at r => rw [e]
    simp only [slotForm_sum,LeanSuite.GlueV10.form_smulM,pairOuter_form] at r
    have rs := congrArg Complex.re r
    have eR : (∑ j,w j*‖slotEvaluation t (z j)‖^2)=0 := by
      simpa only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
        Complex.zero_re,slotEvaluation,Complex.star_def,Complex.mul_conj,Complex.sq_norm] using rs
    have hle := Finset.single_le_sum (f := fun j=>w j*‖slotEvaluation t (z j)‖^2)
      (fun j _=>mul_nonneg (w0 j) (sq_nonneg _)) (Finset.mem_univ k)
    rw [eR] at hle
    have k0 : 0<w k := lt_of_le_of_ne (w0 k) (Ne.symm wk)
    have h0 : slotEvaluation t (z k)=0 := by
      by_cases nz : slotEvaluation t (z k)=0
      · exact nz
      · exact False.elim ((not_lt_of_ge hle) (mul_pos k0 (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr nz))))
    dsimp [t,z] at h0
    rw [quant_product_eval] at h0
    exact (mul_eq_zero.mp h0).resolve_right (quant_projection_active_inner _ (ph q i) (pi q i) _ (hq i))
  have E : slotEvaluation (x-∑ i,u q i) (a k)=slotEvaluation x (a k) := by
    rw [←slotEvaluation_sub]
    have s : (fun i=>slotEvaluation (u q i) (a k))=0 := funext zz
    simp only [slotEvaluation,dotProduct,Pi.star_apply,Finset.sum_apply,star_sum,Finset.sum_mul]
    have ss : (∑ h : A,∑ i,star (u q i h)*a k h) = 0 := by
      rw [Finset.sum_comm]
      change (∑ i,slotEvaluation (u q i) (a k))=0
      simp [zz]
    rw [ss,sub_zero]
  calc
    F x k=F (x-∑ i,u q i) k := by simp only [F,E]
    _ ≤ ∑ q',F (x-∑ i,u q' i) k := Finset.single_le_sum (f:=fun q'=>F (x-∑ i,u q' i) k)
      (fun q' _=>F0 _ k) (Finset.mem_univ q)

theorem quant_exact_zeros_defect_witness (R : M) (p : R.PosSemidef)
    (u : Q→I→A→ℂ) (P : Q→I→Matrix B B ℂ) (x : A→ℂ)
    (ph : ∀ q i,(P q i).IsHermitian) (pi : ∀ q i,P q i*P q i=P q i)
    (zeros : ∀ q i b,R*ᵥprodVec (u q i) (P q i*ᵥb)=0)
    (active : ∀ b : B→ℂ,b≠0 → ∃ q,∀ i,P q i*ᵥb≠0)
    (anchor : (form (marginalL R) x x).re=1)
    (small : ∑ q,(form (marginalL R) (x-∑ i,u q i) (x-∑ i,u q i)).re < 1) :
    ¬productSeparable R := by
  intro sep
  have H := quant_separable_anchor_test_defect R p u P x ph pi zeros active sep
  rw [anchor] at H
  exact (not_lt_of_ge H) small

#print axioms quant_exact_zeros_defect_witness
#print axioms quant_separable_anchor_test_defect
end
end LeanSuite.PPTSlot
