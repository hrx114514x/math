import Suite.PPTActivationEncodingNaimark
import Suite.PPTV15ChoiRealization
namespace PPTActivationEncoding
open LeanSuite.PPTSlot
open PPTActivationFiniteGame
open scoped Matrix Kronecker ComplexOrder BigOperators
noncomputable section
set_option maxHeartbeats 2500000
variable {A B D E : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype E]
  [DecidableEq A] [DecidableEq B] [DecidableEq D] [DecidableEq E]

def sumPairPadding (R : Matrix (A×B) (A×B) ℂ) :
    Matrix ((A⊕D)×(B⊕E)) ((A⊕D)×(B⊕E)) ℂ :=
  Matrix.of fun i j=>match i.1,i.2,j.1,j.2 with
    | .inl a,.inl b,.inl a',.inl b' => R (a,b) (a',b')
    | _,_,_,_ => 0

theorem padding_trace (R : Matrix (A×B) (A×B) ℂ) :
    (sumPairPadding (D:=D) (E:=E) R).trace=R.trace := by
  simp [sumPairPadding,Matrix.trace,Matrix.diag,Fintype.sum_prod_type,Fintype.sum_sum_type]

theorem padding_ptWord (R : Matrix (A×B) (A×B) ℂ) :
    ptWord (sumPairPadding (D:=D) (E:=E) R)=sumPairPadding (ptWord R) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;> rfl

theorem padding_pos (R : Matrix (A×B) (A×B) ℂ) (h : R.PosSemidef) :
    (sumPairPadding (D:=D) (E:=E) R).PosSemidef := by
  let J : Matrix ((A⊕D)×(B⊕E)) (A×B) ℂ := Matrix.of fun i a=>
    if i=(Sum.inl a.1,Sum.inl a.2) then 1 else 0
  have eq : sumPairPadding (D:=D) (E:=E) R=J*R*Jᴴ := by
    ext ⟨i,k⟩ ⟨j,l⟩
    simp only [J,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,
      Fintype.sum_prod_type,Prod.mk.injEq,ite_mul,mul_ite,apply_ite,star_one,star_zero,one_mul,
      mul_one,zero_mul,mul_zero]
    cases i <;> cases j <;> cases k <;> cases l <;>
      simp [sumPairPadding,ite_and,Finset.sum_ite_eq',Finset.sum_ite_eq]
  rw [eq]
  exact h.mul_mul_conjTranspose_same J

theorem padding_actual_Born (R : Matrix (A×B) (A×B) ℂ)
    (P : Matrix (A⊕D) (A⊕D) ℂ) (Q : Matrix (B⊕E) (B⊕E) ℂ) :
    weight (sumPairPadding R) P Q = weight R P.toBlocks₁₁ Q.toBlocks₁₁ := by
  change ((P⊗ₖQ)*sumPairPadding R).trace=((P.toBlocks₁₁⊗ₖQ.toBlocks₁₁)*R).trace
  simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_sum_type,
    sumPairPadding,Matrix.toBlocks₁₁,Matrix.kronecker_apply]

theorem padding_two_parties_actual_outer_Composition
    (R : Matrix (A×B) (A×B) ℂ) :
    let pre : Matrix ((A⊕D)×A) ((A⊕D)×A) ℂ :=
      Matrix.of fun i j=>if i.1=Sum.inl i.2 ∧ j.1=Sum.inl j.2 then 1 else 0
    let post : Matrix (B×(B⊕E)) (B×(B⊕E)) ℂ :=
      Matrix.of fun i j=>if i.2=Sum.inl i.1 ∧ j.2=Sum.inl j.1 then 1 else 0
    sumPairPadding (D:=D) (E:=E) R=entryContract (entryContract pre R) post := by
  dsimp only
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [entryContract,Matrix.of_apply]
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp [sumPairPadding,ite_mul,mul_ite,ite_and,Finset.sum_ite_eq',Finset.sum_ite_eq]

#print axioms padding_actual_Born
#print axioms padding_two_parties_actual_outer_Composition
end
end PPTActivationEncoding
