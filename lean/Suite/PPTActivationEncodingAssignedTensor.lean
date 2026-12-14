import Suite.PPTActivationForwardTensorMeasurement
import Suite.PPTActivationEncodingOuterGram
namespace PPTActivationEncoding
open LeanSuite.PPTSlot
open PPTActivationEffects PPTActivationFiniteGame
open scoped Matrix Kronecker ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 2300000
variable {T A B O : Type} [Fintype T] [DecidableEq T] [Fintype A] [Fintype B] [Fintype O]
  [DecidableEq A] [DecidableEq B] [DecidableEq O]

theorem assigned_tensor_projection (P : T→Matrix A A ℂ)
    (pr : ∀ i,OrthogonalProjection (P i)) : OrthogonalProjection (tensorProductMatrix P) := by
  constructor
  · change (tensorProductMatrix P)ᴴ=tensorProductMatrix P
    rw [tensorProductMatrix_conjTranspose]
    exact congrArg _ (funext (fun i=>(pr i).1))
  · rw [tensorProductMatrix_mul]
    exact congrArg _ (funext (fun i=>(pr i).2))

theorem assigned_tensor_povm (U : T→O→Matrix A A ℂ) (pU : ∀ i,POVM (U i)) :
    POVM (fun w : T→O=>tensorProductMatrix (fun i=>U i (w i))) := by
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

theorem assigned_tensor_Born_factorization
    (R : T→Matrix (A×B) (A×B) ℂ) (E : T→Matrix A A ℂ) (F : T→Matrix B B ℂ) :
    weight (partyTensorPower R) (tensorProductMatrix E) (tensorProductMatrix F) =
      ∏ t,weight (R t) (E t) (F t) := by
  have eq : tensorProductMatrix E⊗ₖtensorProductMatrix F=
      partyTensorPower (fun t=>E t⊗ₖF t) := by
    ext p q
    change (∏ t,E t (p.1 t) (q.1 t))*(∏ t,F t (p.2 t) (q.2 t)) =
      ∏ t,E t (p.1 t) (q.1 t)*F t (p.2 t) (q.2 t)
    exact (Finset.prod_mul_distrib).symm
  simp only [weight,eq,partyTensorPower_mul,partyTensorPower_trace]

def idleMeasurement (o₀ : O) (o : O) : Matrix A A ℂ := if o=o₀ then 1 else 0

theorem idle_measurement_projection (o₀ o : O) :
    OrthogonalProjection (idleMeasurement (A:=A) o₀ o) := by
  unfold idleMeasurement
  split <;> simp [OrthogonalProjection,Matrix.isHermitian_one,Matrix.isHermitian_zero]

theorem idle_measurement_povm (o₀ : O) : POVM (idleMeasurement (A:=A) o₀) := by
  exact ⟨fun i=>by
    unfold idleMeasurement
    split <;> simp [Matrix.PosSemidef.one,Matrix.PosSemidef.zero],
    by simp [idleMeasurement]⟩

theorem idle_measurement_commutes (o₀ o : O) (M : Matrix A A ℂ) :
    Commute (idleMeasurement o₀ o) M := by
  unfold idleMeasurement
  split <;> simp [Commute,SemiconjBy]

#print axioms assigned_tensor_Born_factorization
#print axioms idle_measurement_povm
end
end PPTActivationEncoding
