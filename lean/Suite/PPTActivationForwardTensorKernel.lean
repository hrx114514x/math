import Suite.PPTActivationForwardProjector
import Suite.PPTV15TensorMarginal
import Suite.PPTV15TensorPSD
namespace PPTActivationForward
open LeanSuite.PPTSlot (pairOuter tensorProductMatrix tensorProductVec partyTensorPower)
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {A B I : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype I]
variable {n : ℕ}
local notation "D" => (Fin n→A)
local notation "Y" => (Fin n→B)

def bobSliceRow (R : Matrix (A×B) (A×B) ℂ) (b : B→ℂ) (i : A×B) (j : A) : ℂ :=
  ∑ k : B,R i (j,k)*b k

theorem bob_slice_vanishes_on_alice
    (R : Matrix (A×B) (A×B) ℂ) (b : B→ℂ) (a : A→ℂ)
    (hz : R*ᵥPPTProductKernel.tensor a b=0) (i : A×B) :
    ∑ j,bobSliceRow R b i j*a j=0 := by
  have h := congrFun hz i
  simp only [Matrix.mulVec,dotProduct,PPTProductKernel.tensor,Fintype.sum_prod_type,Pi.zero_apply] at h
  rw [←h]
  unfold bobSliceRow
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _=>Finset.sum_congr rfl (fun _ _=>by ring))

theorem bob_slice_respects_alice_forbidden
    (R : Matrix (A×B) (A×B) ℂ) (b : B→ℂ) (a : A→ℂ)
    (hz : R*ᵥPPTProductKernel.tensor a b=0) (i : A×B) (j : A) :
    ∑ k,bobSliceRow R b i k*aliceForbidden a k j=bobSliceRow R b i j := by
  classical
  simp only [aliceForbidden,Matrix.sub_apply,pairOuter,mul_sub,Finset.sum_sub_distrib,←mul_assoc,
    ←Finset.sum_mul,bob_slice_vanishes_on_alice R b a hz,zero_mul,sub_zero]
  simp [Matrix.one_apply]

theorem product_power_slice_row
    (R : Matrix (A×B) (A×B) ℂ) (b : Fin n→B→ℂ) (x : D→ℂ) (i : D) (j : Y) :
    ((partyTensorPower (fun _ : Fin n=>R))*ᵥPPTProductKernel.tensor x (tensorProductVec b)) (i,j)=
      ∑ k : D,(∏ t,bobSliceRow R (b t) (i t,j t) (k t))*x k := by
  simp only [Matrix.mulVec,dotProduct,partyTensorPower,Matrix.of_apply,PPTProductKernel.tensor,
    tensorProductVec,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = ∑ l : Y,(∏ t,R (i t,j t) (k t,l t)*b t (l t))*x k := by
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.prod_mul_distrib]
      ring
    _ = _ := by
      rw [←Finset.sum_mul,←Fintype.prod_sum (fun t l=>R (i t,j t) (k t,l)*b t l)]
      rfl

theorem tensor_forbidden_kernel_transfer
    (R : Matrix (A×B) (A×B) ℂ) (a : I→A→ℂ) (b : I→B→ℂ)
    (hz : ∀ i,R*ᵥPPTProductKernel.tensor (a i) (b i)=0)
    (w : Fin n→I) (x : D→ℂ)
    (hx : tensorProductMatrix (fun t=>aliceForbidden (a (w t)))*ᵥx=0) :
    (partyTensorPower (fun _ : Fin n=>R))*ᵥPPTProductKernel.tensor x
      (tensorProductVec (fun t=>b (w t)))=0 := by
  classical
  let v := fun t=>b (w t)
  let Q := fun t=>aliceForbidden (a (w t))
  funext i
  rw [show i=(i.1,i.2) from rfl,product_power_slice_row]
  change (∑ k : D,(∏ t,bobSliceRow R (v t) (i.1 t,i.2 t) (k t))*x k)=0
  let F (k : D) := ∏ t,bobSliceRow R (v t) (i.1 t,i.2 t) (k t)
  have hq (j : D) : (∑ k : D,F k*tensorProductMatrix Q k j)=F j := by
    simp only [F,tensorProductMatrix,Matrix.of_apply,←Finset.prod_mul_distrib]
    rw [←Fintype.prod_sum (fun t k=>bobSliceRow R (v t) (i.1 t,i.2 t) k*Q t k (j t))]
    exact Finset.prod_congr rfl (fun t _=>bob_slice_respects_alice_forbidden R (v t) (a (w t))
      (hz (w t)) (i.1 t,i.2 t) (j t))
  calc
    _ = ∑ k : D,F k*((tensorProductMatrix Q)*ᵥx) k := by
      symm
      simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,←mul_assoc]
      rw [Finset.sum_comm]
      simp only [←Finset.sum_mul,hq]
      rfl
    _ = _ := by
      rw [hx]
      simp

theorem tensor_forbidden_word_is_projection
    (a : I→A→ℂ) (an : ∀ i, LeanSuite.PPTSlot.quadSize (a i)=1) (w : Fin n→I) :
    PPTActivationEffects.OrthogonalProjection
      (tensorProductMatrix (fun t=>aliceForbidden (a (w t)))) := by
  let Q := fun t=>aliceForbidden (a (w t))
  have hQ (t : Fin n) := alice_forbidden_orthogonal (a (w t)) (an (w t))
  constructor
  · change (tensorProductMatrix Q)ᴴ=tensorProductMatrix Q
    rw [LeanSuite.PPTSlot.tensorProductMatrix_conjTranspose]
    exact congrArg _ (funext (fun t=>(hQ t).1))
  · rw [LeanSuite.PPTSlot.tensorProductMatrix_mul]
    exact congrArg (fun V : Fin n→Matrix A A ℂ=>tensorProductMatrix V) (funext (fun t=>(hQ t).2))

#print axioms tensor_forbidden_kernel_transfer
end
end PPTActivationForward
