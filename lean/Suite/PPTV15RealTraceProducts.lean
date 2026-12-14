import Suite.PPTV15RestorePairBounds
import Suite.PPTV15PairedContraction

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
variable {R A B : Type} [Fintype R] [Fintype A] [Fintype B] [DecidableEq R] [DecidableEq A] [DecidableEq B]

theorem trace_psd_complex_nonneg (X : Matrix A A ℂ) (hX : X.PosSemidef) : 0≤X.trace := by
  rw [Matrix.trace]
  apply Finset.sum_nonneg
  intro i _
  rw [Matrix.diag_apply,← diagonal_form_single X i]
  exact hX.2 _

theorem psd_product_trace_complex_nonneg (P X : Matrix A A ℂ)
    (hP : P.PosSemidef) (hX : X.PosSemidef) : 0≤(P*X).trace := by
  let S := hX.sqrt
  have hS : Sᴴ=S := hX.posSemidef_sqrt.isHermitian
  have hSq : S*S=X := hX.sqrt_mul_self
  have hz := hP.mul_mul_conjTranspose_same S
  rw [hS] at hz
  have e : (S*P*S).trace=(P*X).trace := by
    rw [Matrix.mul_assoc,Matrix.trace_mul_comm S,Matrix.mul_assoc,hSq]
  rw [← e]
  exact trace_psd_complex_nonneg _ hz

theorem trace_pair_identity_bobMarginal (P : Matrix A A ℂ) (X : Matrix (A×B) (A×B) ℂ) :
    (((P ⊗ₖ (1:Matrix B B ℂ))*X).trace)=(P*bobMarginal X).trace := by
  rw [← Matrix.transpose_transpose P,← trace_bob_contract Pᵀ,Matrix.one_mul,
    trace_contractLocal,Matrix.transpose_transpose]

theorem trace_tensor_marginal_real (P : R→Matrix A A ℂ) (X : R→Matrix (A×B) (A×B) ℂ)
    (p : ∀ i, (P i).PosSemidef) (q : ∀ i, (X i).PosSemidef) :
    ((tensorProductMatrix P)*bobMarginal (partyTensorPower X)).trace.re
      = ∏ i, ((P i)*bobMarginal (X i)).trace.re := by
  have e (i : R) : 0≤(((P i) ⊗ₖ (1:Matrix B B ℂ))*X i).trace :=
    psd_product_trace_complex_nonneg _ _ (kronecker_psd_explicit _ _ (p i) Matrix.PosSemidef.one) (q i)
  have h := paired_trace_real_factorization X P (fun _ => (1:Matrix B B ℂ)) e
  have I1 : tensorProductMatrix (fun _ : R => (1:Matrix B B ℂ))=1 :=
    by
      classical
      ext i j
      by_cases eq : i=j
      · subst j
        simp [tensorProductMatrix,Matrix.one_apply]
      · obtain ⟨r,hr⟩ : ∃ r,i r≠j r := by
          by_contra! h
          exact eq (funext h)
        simp only [tensorProductMatrix,Matrix.of_apply,Matrix.one_apply,if_neg eq]
        exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])
  rw [I1] at h
  simpa only [trace_pair_identity_bobMarginal] using h

#print axioms psd_product_trace_complex_nonneg
#print axioms trace_tensor_marginal_real
end
end LeanSuite.PPTSlot
