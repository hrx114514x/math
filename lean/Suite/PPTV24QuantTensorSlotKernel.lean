import Suite.PPTV15TensorPSD
import Suite.PPTV15SlotOps
import Suite.GlueV11Place
import Mathlib.Logic.Equiv.Prod
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
open LeanSuite.GlueV10 (tensorVec)
noncomputable section
variable {I A B : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype B]

theorem quant_partyTensor_mul_product_left (X : I→Matrix (A×B) (A×B) ℂ)
    (v : I→A→ℂ) (y : (I→B)→ℂ) (p : (I→A)×(I→B)) :
    (partyTensorPower X*ᵥtensorVec (tensorProductVec v) y) p =
      ∑ b : I→B, y b*∏ i,∑ a : A,X i (p.1 i,p.2 i) (a,b i)*v i a := by
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp only [partyTensorPower,tensorVec,tensorProductVec,Matrix.of_apply]
  rw [Fintype.prod_sum (fun i a=>X i (p.1 i,p.2 i) (a,b i)*v i a),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.prod_mul_distrib]
  ring

theorem quant_partyTensor_slot_kernel (X : I→Matrix (A×B) (A×B) ℂ)
    (v : I→A→ℂ) (y : (I→B)→ℂ) (r : I)
    (h : ∀ d : I→B, X r*ᵥtensorVec (v r) (slice r d y)=0) :
    partyTensorPower X*ᵥtensorVec (tensorProductVec v) y=0 := by
  funext p
  rw [quant_partyTensor_mul_product_left]
  let K (i : I) (b : B) := ∑ a : A,X i (p.1 i,p.2 i) (a,b)*v i a
  change (∑ b : I→B,y b*∏ i,K i (b i))=0
  let e : (I→B)≃(B×({i // i≠r}→B)) := Equiv.piSplitAt r (fun _=>B)
  let F (d : I→B) := y d*∏ i,K i (d i)
  have split : (∑ d : I→B,F d)=∑ z : {i // i≠r}→B,∑ b : B,F (e.symm (b,z)) := by
    rw [←Equiv.sum_comp e.symm F,Fintype.sum_prod_type,Finset.sum_comm]
  change (∑ d,F d)=0
  rw [split]
  apply Finset.sum_eq_zero
  intro z _
  let d := e.symm (p.2 r,z)
  have ee (b : B) : e.symm (b,z)=Function.update d r b := by
    funext i
    by_cases hi : i=r
    · subst i
      simp [e,Equiv.piSplitAt]
    · simp [e,d,Equiv.piSplitAt,hi,Function.update_of_ne]
  let k := ∏ i∈(Finset.univ : Finset I).erase r,K i (d i)
  have eq (b : B) : F (e.symm (b,z))=k*(K r b*(slice r d y) b) := by
    dsimp [F,slice]
    rw [ee,←Finset.prod_erase_mul _ _ (Finset.mem_univ r),Function.update_self]
    have e0 : (∏ i∈(Finset.univ : Finset I).erase r,K i ((Function.update d r b) i))=k := by
      unfold k
      apply Finset.prod_congr rfl
      intro i hi
      rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    rw [e0]
    ring
  simp_rw [eq,←Finset.mul_sum]
  have h' := congrFun (h d) (p.1 r,p.2 r)
  have hh : (∑ b,K r b*slice r d y b)=0 := by
    change (∑ j : A×B,X r (p.1 r,p.2 r) j*tensorVec (v r) (slice r d y) j)=0 at h'
    simp only [Fintype.sum_prod_type,tensorVec] at h'
    dsimp only [K]
    simp only [Finset.sum_mul, mul_assoc]
    rwa [Finset.sum_comm]
  rw [hh,mul_zero]

theorem quant_partyTensor_projected_slot_kernel (X : I→Matrix (A×B) (A×B) ℂ)
    (v : I→A→ℂ) (y : (I→B)→ℂ) (r : I) (P : Matrix B B ℂ)
    (active : slotAct r P y=y)
    (h : ∀ b : B→ℂ, X r*ᵥtensorVec (v r) (P*ᵥb)=0) :
    partyTensorPower X*ᵥtensorVec (tensorProductVec v) y=0 := by
  apply quant_partyTensor_slot_kernel X v y r
  intro d
  have E : P*ᵥslice r d y=slice r d y := by
    funext b
    rw [←slotAct_slice,active]
    rfl
  rw [←E]
  exact h _

#print axioms quant_partyTensor_projected_slot_kernel
end
end LeanSuite.PPTSlot
