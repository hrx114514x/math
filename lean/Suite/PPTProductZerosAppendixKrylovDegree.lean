import Suite.PPTProductZerosAppendixKrylovFractionFree
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots

open Polynomial
open scoped Matrix BigOperators
namespace LeanSuite.PPTSlot
set_option maxHeartbeats 900000
noncomputable section

def pencilAppendixHPoly : Matrix (Fin 5) (Fin 5) (Polynomial ℤ) :=
  Matrix.diagonal (fun i => C (pencilAppendixKrylovRates i ^ 2) + X*C (pencilAppendixKrylovRates i)+1)
    - Matrix.of (fun _ _ => 1)

def pencilAppendixKPoly : Matrix (Fin 5) (Fin 5) (Polynomial ℤ) :=
  Matrix.of fun i j => ((fun k => X-C (pencilAppendixKrylovRates k)) ᵥ* pencilAppendixHPoly^i.val) j

def pencilAppendixPoly : Polynomial ℤ := pencilAppendixEval X pencilAppendixCoefficients

private theorem appendix31Degree_mul {n m : ℕ} {p q : Polynomial ℤ}
    (a : p.natDegree ≤ n) (b : q.natDegree ≤ m) : (p*q).natDegree ≤ n+m :=
  natDegree_mul_le_of_le a b

private theorem appendixH_degree (i j : Fin 5) : (pencilAppendixHPoly i j).natDegree ≤ 1 := by
  unfold pencilAppendixHPoly
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.diagonal_apply]
  refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
  split_ifs
  · apply natDegree_add_le_of_degree_le _ (by simp)
    apply natDegree_add_le_of_degree_le (by simp)
    have h := appendix31Degree_mul (p:=X) (q:=C (pencilAppendixKrylovRates i))
      (n:=1) (m:=0) (by simp) (by simp)
    simpa using h
  · simp

private theorem appendixH_pow_degree (n : ℕ) (i j : Fin 5) :
    ((pencilAppendixHPoly^n) i j).natDegree ≤ n := by
  induction n generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact natDegree_sum_le_of_forall_le _ _ (fun k _ => appendix31Degree_mul (ih i k) (appendixH_degree k j))

private theorem appendixK_degree (i j : Fin 5) : (pencilAppendixKPoly i j).natDegree ≤ i.val+1 := by
  unfold pencilAppendixKPoly
  simp only [Matrix.of_apply, Matrix.vecMul, dotProduct]
  apply natDegree_sum_le_of_forall_le
  intro k _
  simpa [Nat.add_comm] using
    appendix31Degree_mul (n:=1) ((natDegree_sub_le (X : Polynomial ℤ) (C (pencilAppendixKrylovRates k))).trans (by simp)) (appendixH_pow_degree i.val k j)

theorem pencil_appendix_krylov_det_natDegree_le : pencilAppendixKPoly.det.natDegree ≤ 15 := by
  rw [Matrix.det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  have hs : (∑ i : Fin 5, ((σ i).val+1)) = 15 := by
    exact (Equiv.sum_comp σ (fun i : Fin 5 => i.val+1)).trans (show (∑ i : Fin 5, (i.val+1)) = 15 from by decide)
  have hp : (∏ i, pencilAppendixKPoly (σ i) i).natDegree ≤ 15 :=
    (natDegree_prod_le _ _).trans ((Finset.sum_le_sum (fun i _ => appendixK_degree (σ i) i)).trans hs.le)
  simpa only [natDegree_intCast, zero_add] using (natDegree_mul_le (p:=((Equiv.Perm.sign σ : ℤ) : Polynomial ℤ))
    (q:=(∏ i, pencilAppendixKPoly (σ i) i))).trans (Nat.add_le_add_left hp _)

private theorem appendixEval_degree (p : List ℤ) : (pencilAppendixEval (X : Polynomial ℤ) p).natDegree ≤ p.length-1 := by
  induction p with
  | nil => simp [pencilAppendixEval]
  | cons c cs ih =>
    cases cs with
    | nil => simp [pencilAppendixEval]
    | cons d ds =>
      simp only [pencilAppendixEval, List.length_cons] at ih ⊢
      apply natDegree_add_le_of_degree_le (by simp)
      have h := appendix31Degree_mul (p:=X) (n:=1) (by simp) ih
      simpa [Nat.add_comm] using h

private theorem appendixEval_poly_eval (t : ℤ) (p : List ℤ) :
    eval t (pencilAppendixEval (X : Polynomial ℤ) p) = pencilAppendixEval t p := by
  induction p with
  | nil => simp [pencilAppendixEval]
  | cons c cs ih => simp [pencilAppendixEval, ih]

private theorem appendixH_eval (t : ℤ) :
    (evalRingHom t).mapMatrix pencilAppendixHPoly = pencilAppendixKrylovH t := by
  ext i j
  simp only [pencilAppendixHPoly,pencilAppendixKrylovH,RingHom.mapMatrix_apply,Matrix.map_apply,
    Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply]
  split_ifs <;> simp

private theorem appendixK_eval (t : ℤ) :
    (evalRingHom t).mapMatrix pencilAppendixKPoly = pencilAppendixKrylovAt t := by
  ext i j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,pencilAppendixKPoly,pencilAppendixKrylovAt,Matrix.of_apply]
  rw [RingHom.map_vecMul]
  have E : Matrix.map (pencilAppendixHPoly^i.val) (evalRingHom t) = (pencilAppendixKrylovH t)^i.val := by
    change (evalRingHom t).mapMatrix (pencilAppendixHPoly ^ i.val) = _
    rw [map_pow,appendixH_eval]
  rw [E]
  simp [Function.comp_def]

/-- Identification for all formal parameters, not only the 16 test points. -/
theorem pencil_appendix_exact_krylov_polynomial_of_sixteen_evals
    (h : ∀ t : Fin 16, (pencilAppendixKrylovAt (t.val : ℤ)).det =
      pencilAppendixKrylovVandermonde * pencilAppendixEval (t.val : ℤ) pencilAppendixCoefficients) :
    pencilAppendixKPoly.det = C pencilAppendixKrylovVandermonde * pencilAppendixPoly := by
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f:=fun i : Fin 16 => (i.val:ℤ))
  · intro i j h
    change (i.val : ℤ) = (j.val : ℤ) at h
    exact Fin.ext (by exact_mod_cast h)
  · intro i
    rw [eval_sub, eval_mul, eval_C, pencilAppendixPoly, appendixEval_poly_eval]
    change (evalRingHom (i.val:ℤ)) pencilAppendixKPoly.det - _ = 0
    rw [RingHom.map_det, appendixK_eval, h, sub_self]
  · have hb : (C pencilAppendixKrylovVandermonde * pencilAppendixPoly).natDegree ≤ 15 := by
      exact zero_add 15 ▸ appendix31Degree_mul (n:=0) (by simp)
        (appendixEval_degree pencilAppendixCoefficients)
    exact lt_of_le_of_lt (natDegree_sub_le_of_le pencil_appendix_krylov_det_natDegree_le hb) (by decide)

#print axioms pencil_appendix_krylov_det_natDegree_le
#print axioms pencil_appendix_exact_krylov_polynomial_of_sixteen_evals
end
end LeanSuite.PPTSlot

