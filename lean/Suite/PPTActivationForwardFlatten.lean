import Suite.PPTActivationForwardTensorMeasurement
namespace PPTActivationForward
open LeanSuite.PPTSlot (partyTensorPower)
open PPTActivationFiniteGame
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
variable {A B A' B' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
  [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B']
set_option maxHeartbeats 1500000

def tensorGridEquiv (A : Type) (k n : ℕ) :
    (Fin (k*n)→A) ≃ (Fin k→Fin n→A) where
  toFun v i j := v ((finProdFinEquiv (m:=k) (n:=n)) (i,j))
  invFun w i := w ((finProdFinEquiv (m:=k) (n:=n)).symm i).1 ((finProdFinEquiv (m:=k) (n:=n)).symm i).2
  left_inv v := by
    funext i
    change v ((finProdFinEquiv (m:=k) (n:=n)) ((finProdFinEquiv (m:=k) (n:=n)).symm i))=v i
    rw [Equiv.apply_symm_apply]
  right_inv w := by funext i j; simp

theorem flatten_actual_tensor_power (R : Matrix (A×B) (A×B) ℂ) (k n : ℕ) :
    (partyTensorPower (fun _ : Fin k=>partyTensorPower (fun _ : Fin n=>R))).submatrix
      ((tensorGridEquiv A k n).prodCongr (tensorGridEquiv B k n))
      ((tensorGridEquiv A k n).prodCongr (tensorGridEquiv B k n)) =
      partyTensorPower (fun _ : Fin (k*n)=>R) := by
  ext i j
  simp only [partyTensorPower,Matrix.of_apply,Matrix.submatrix_apply,Equiv.prodCongr_apply,
    tensorGridEquiv,Equiv.coe_fn_mk]
  let f (x : Fin (k*n)) := R (i.1 x,i.2 x) (j.1 x,j.2 x)
  let e := finProdFinEquiv (m:=k) (n:=n)
  exact (Fintype.prod_prod_type (fun a=>f (e a))).symm.trans (Equiv.prod_comp e f)

theorem povm_reindex_equiv {O : Type} [Fintype O] (e : A'≃A)
    (U : O→Matrix A A ℂ) (hU : POVM U) : POVM (fun o=>(U o).submatrix e e) := by
  constructor
  · intro o
    exact (hU.1 o).submatrix e
  · calc
      _ = (∑ o,U o).submatrix e e := by
        ext i j
        simp only [Matrix.sum_apply,Matrix.submatrix_apply]
      _ = _ := by rw [hU.2,Matrix.submatrix_one_equiv]

theorem weight_reindex_equiv (e : A'≃A) (f : B'≃B)
    (R : Matrix (A×B) (A×B) ℂ) (U : Matrix A A ℂ) (V : Matrix B B ℂ) :
    weight (R.submatrix (e.prodCongr f) (e.prodCongr f)) (U.submatrix e e) (V.submatrix f f)=weight R U V := by
  let E := e.prodCongr f
  have K : (U.submatrix e e)⊗ₖ(V.submatrix f f)=(U⊗ₖV).submatrix E E := rfl
  unfold weight
  rw [K,Matrix.submatrix_mul_equiv]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.submatrix_apply]
  exact Equiv.sum_comp E (fun i=>((U⊗ₖV)*R) i i)

#print axioms flatten_actual_tensor_power
#print axioms weight_reindex_equiv
end
end PPTActivationForward
