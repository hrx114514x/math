import Suite.PPTActivationForwardNormBridge
import Suite.PPTActivationAdaptive
import Suite.PPTActivationPower
import Suite.PPTV15RestoredCompressionStep
namespace PPTActivationForward
open LeanSuite.PPTSlot (tensorProductMatrix tensorProductMatrix_mul tensorProductMatrix_conjTranspose
  tensorProductMatrix_ones tensorProductMatrix_pos)
open scoped Matrix Matrix.L2OpNorm Kronecker ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 1900000
variable {A : Type} [Fintype A] [DecidableEq A]

theorem tensor_matrix_head_entry {k : ℕ} (Q : Fin (k+1)→Matrix A A ℂ)
    (a b : Fin (k+1)→A) :
    tensorProductMatrix Q a b=Q 0 (a 0) (b 0)*
      tensorProductMatrix (fun i : Fin k=>Q i.succ) (Fin.tail a) (Fin.tail b) := by
  simp only [tensorProductMatrix,Matrix.of_apply,Fin.prod_univ_succ,Fin.tail]

theorem cap_tensor_psd : ∀ {k : ℕ} (Q : Fin k→Matrix A A ℂ) (c : Fin k→ℝ),
    (∀ i,0≤c i) → (∀ i,(Q i).PosSemidef) →
    (∀ i,((c i:ℂ)•(1:Matrix A A ℂ)-Q i).PosSemidef) →
    (((∏ i,c i:ℝ):ℂ)•(1:Matrix (Fin k→A) (Fin k→A) ℂ)-tensorProductMatrix Q).PosSemidef := by
  classical
  intro k
  induction k with
  | zero =>
    intro Q c _ _ _
    rw [show Q=(fun _ : Fin 0=>(1:Matrix A A ℂ)) from funext (fun i=>Fin.elim0 i),tensorProductMatrix_ones]
    simp only [Finset.prod_of_isEmpty,Complex.ofReal_one,one_smul,sub_self]
    exact Matrix.PosSemidef.zero
  | succ k ih =>
    intro Q c c0 pQ cap
    let Tail := tensorProductMatrix (fun i : Fin k=>Q i.succ)
    let C := ∏ i : Fin k,c i.succ
    have TailCap : ((C:ℂ)•(1:Matrix (Fin k→A) (Fin k→A) ℂ)-Tail).PosSemidef :=
      ih _ _ (fun i=>c0 _) (fun i=>pQ _) (fun i=>cap _)
    have H := PPTActivationAdaptive.backward_condition
      (fun _ : Unit=>(1:ℝ)) (fun _=>zero_le_one) (c 0) C (Finset.prod_nonneg (fun i _=>c0 _))
      (fun _=>(Q 0)) (fun _=>Tail) (fun _=>pQ 0) (by simpa using cap 0) (fun _=>TailCap)
    have H' : ((((c 0*C:ℝ):ℂ)• (1:Matrix (A×(Fin k→A)) (A×(Fin k→A)) ℂ))-
      (Q 0⊗ₖTail)).PosSemidef := by simpa using H
    let e := (Fin.consEquiv (fun _ : Fin (k+1)=>A)).symm
    have eq : (Q 0⊗ₖTail).submatrix e e=tensorProductMatrix Q := by
      ext a b
      rw [tensor_matrix_head_entry]
      rfl
    have Eq1 : (1:Matrix (A×(Fin k→A)) (A×(Fin k→A)) ℂ).submatrix e e=1 :=
      Matrix.submatrix_one e e.injective
    have hh := H'.submatrix e
    change
      (((c 0*C:ℝ):ℂ)•((1:Matrix (A×(Fin k→A)) (A×(Fin k→A)) ℂ).submatrix e e)-
        (Q 0⊗ₖTail).submatrix e e).PosSemidef at hh
    rw [Eq1,eq] at hh
    simpa only [Fin.prod_univ_succ,C] using hh

theorem tensor_matrix_operator_norm_le_product {k : ℕ} (X : Fin k→Matrix A A ℂ) :
    ‖tensorProductMatrix X‖≤∏ i,‖X i‖ := by
  let Q (i : Fin k) := (X i)ᴴ*X i
  let c (i : Fin k) := ‖X i‖^2
  have c0 (i : Fin k) : 0≤c i := sq_nonneg _
  have pQ (i : Fin k) : (Q i).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _
  have hQ (i : Fin k) : ‖Q i‖≤c i := by
    change ‖(X i)ᴴ*X i‖≤‖X i‖^2
    rw [Matrix.l2_opNorm_conjTranspose_mul_self,pow_two]
  have cc := cap_tensor_psd Q c c0 pQ (fun i=>(matrix_positive_operator_cap_iff _ (pQ i) _ (c0 i)).1 (hQ i))
  have hh := (matrix_positive_operator_cap_iff _ (tensorProductMatrix_pos Q pQ)
    (∏ i,c i) (Finset.prod_nonneg (fun i _=>c0 i))).2 cc
  change ‖tensorProductMatrix (fun i=>(X i)ᴴ*X i)‖≤∏ i,‖X i‖^2 at hh
  rw [←tensorProductMatrix_mul,←tensorProductMatrix_conjTranspose,Matrix.l2_opNorm_conjTranspose_mul_self,
    Finset.prod_pow,←pow_two] at hh
  exact (sq_le_sq₀ (norm_nonneg _) (Finset.prod_nonneg (fun _ _=>norm_nonneg _))).mp hh

theorem word_product_tensor_commutes {r k : ℕ} (X : Fin r→Fin k→Matrix A A ℂ) :
    PPTActivationPower.wordProduct r (fun i=>tensorProductMatrix (X i)) =
      tensorProductMatrix (fun j=>PPTActivationPower.wordProduct r (fun i=>X i j)) := by
  induction r with
  | zero => simp only [PPTActivationPower.wordProduct,tensorProductMatrix_ones]
  | succ r ih =>
    rw [PPTActivationPower.wordProduct,ih,tensorProductMatrix_mul]
    rfl

#print axioms cap_tensor_psd
#print axioms tensor_matrix_operator_norm_le_product
#print axioms word_product_tensor_commutes
end
end PPTActivationForward
