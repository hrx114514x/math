import Suite.PPTActivationFiniteGame
import Suite.PPTV15RestoredCompressionStep
import Suite.PPTV15TensorPairTrace
namespace PPTActivationForward
open LeanSuite.PPTSlot (tensorProductMatrix tensorProductMatrix_mul tensorProductMatrix_pos
  tensorProductMatrix_conjTranspose tensorProductMatrix_ones partyTensorPower partyTensorPower_trace)
open PPTActivationFiniteGame PPTActivationSteering PPTActivationEffects
open scoped Matrix Matrix.L2OpNorm ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 1700000
variable {A B O : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype O]
variable {k : ℕ}

theorem conditional_tensor_product
    (R : Fin k→Matrix (A×B) (A×B) ℂ) (E : Fin k→Matrix A A ℂ) :
    conditional (partyTensorPower R) (tensorProductMatrix E)=
      tensorProductMatrix (fun t=>conditional (R t) (E t)) := by
  classical
  ext j l
  simp only [conditional,partyTensorPower,tensorProductMatrix,Matrix.of_apply,←Finset.prod_mul_distrib]
  let f (t : Fin k) (a b : A) := E t a b*R t (b,j t) (a,l t)
  change (∑ p : Fin k→A,∑ q : Fin k→A,∏ t,f t (p t) (q t))=
    ∏ t,∑ a,∑ b,f t a b
  calc
    _ = ∑ p : Fin k→A,∏ t,∑ b,f t (p t) b :=
      Finset.sum_congr rfl (fun p _=>(Fintype.prod_sum (fun t b=>f t (p t) b)).symm)
    _ = _ := (Fintype.prod_sum (fun t a=>∑ b,f t a b)).symm

theorem tensor_povm (U : Fin k→O→Matrix A A ℂ) (pU : ∀ i,POVM (U i)) :
    POVM (fun w : Fin k→O=>tensorProductMatrix (fun i=>U i (w i))) := by
  classical
  constructor
  · intro w
    exact tensorProductMatrix_pos _ (fun i=>(pU i).1 _)
  · rw [←tensorProductMatrix_ones]
    ext a b
    simp only [Matrix.sum_apply,tensorProductMatrix,Matrix.of_apply]
    rw [← Fintype.prod_sum (fun i o=>U i o (a i) (b i))]
    congr 1
    funext i
    simpa only [Matrix.sum_apply] using congrFun (congrFun (pU i).2 (a i)) (b i)

theorem tensor_projection (P : Fin k→Matrix B B ℂ)
    (pr : ∀ i,OrthogonalProjection (P i)) : OrthogonalProjection (tensorProductMatrix P) := by
  constructor
  · change (tensorProductMatrix P)ᴴ=tensorProductMatrix P
    rw [tensorProductMatrix_conjTranspose]
    exact congrArg _ (funext (fun i=>(pr i).1))
  · rw [tensorProductMatrix_mul]
    exact congrArg _ (funext (fun i=>(pr i).2))

theorem tensor_conditional_support
    (R : Fin k→Matrix (A×B) (A×B) ℂ) (E : Fin k→Matrix A A ℂ) (P : Fin k→Matrix B B ℂ)
    (h : ∀ i,P i*conditional (R i) (E i)=conditional (R i) (E i)) :
    tensorProductMatrix P*conditional (partyTensorPower R) (tensorProductMatrix E)=
      conditional (partyTensorPower R) (tensorProductMatrix E) := by
  rw [conditional_tensor_product,tensorProductMatrix_mul]
  exact congrArg _ (funext h)

#print axioms conditional_tensor_product
#print axioms tensor_povm
#print axioms tensor_conditional_support
end
end PPTActivationForward
