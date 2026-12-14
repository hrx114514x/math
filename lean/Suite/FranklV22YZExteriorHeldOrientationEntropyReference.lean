import Suite.FranklV22YZExteriorHeldOrientationConditionalKLDifference
import Suite.FranklV22ThreeCopyTensorKL

namespace FranklV22YZExteriorHeldReference
open Finset Real FranklV22YZEndpointGibbs FranklV22YZReceiptFuture
open scoped BigOperators
open Classical
variable {I A B : Type*} [Fintype I] [Fintype A] [Fintype B] [DecidableEq B]

theorem push_pointwise_product_reference (f : I→A→B) (q : I→A→ℝ) (y : I→B) :
    push (fun (z : I→A) i=>f i (z i)) (fun z=>∏ i,q i (z i)) y=
      ∏ i,push (f i) (q i) (y i) := by
  unfold push
  simp only [sum_filter]
  trans ∑ z : I→A,∏ i,if f i (z i)=y i then q i (z i) else 0
  swap
  · exact (Fintype.prod_sum (fun i a=>if f i a=y i then q i a else 0)).symm
  apply sum_congr rfl
  intro z _
  by_cases E : ∀ i,f i (z i)=y i
  · have H : (fun i=>f i (z i))=y := funext E
    simp [H,E]
  · have H : (fun i=>f i (z i))≠y := fun H=>E (congrFun H)
    obtain ⟨i,I⟩ := not_forall.mp E
    rw [if_neg H,prod_eq_zero (mem_univ i) (if_neg I)]

/-- Product of the actual one-site marginals has KL exactly equal to the
finite total correlation. Off-support singleton atoms need not be positive. -/
theorem product_own_marginal_KL_is_TC [DecidableEq I] [DecidableEq A]
    (P : (I→A)→ℝ) (P0 : ∀ z,0≤P z) :
    KL P (fun z=>∏ i,push (fun w=>w i) P (z i))=
      (∑ i,H (push (fun w=>w i) P))-H P := by
  let m := fun i=>FranklV22ThreeCopyTensorKL.marginal P i
  have M (i : I) : push (fun w=>w i) P=m i := rfl
  have S (z : I→A) (Z : 0<P z) (i : I) : 0<m i (z i) :=
    Z.trans_le (single_le_sum (s:=univ.filter (fun a : I→A=>a i=z i)) (fun j _=>P0 j) (by simp))
  have C := FranklV22ThreeCopyTensorKL.product_cross P m P0 S
  simp_rw [M]
  unfold KL H FranklV22YZEndpointGibbs.E
  simp only [mul_sub,sum_sub_distrib,sum_neg_distrib] at C ⊢
  linarith only [C]

end FranklV22YZExteriorHeldReference
#print axioms FranklV22YZExteriorHeldReference.product_own_marginal_KL_is_TC

