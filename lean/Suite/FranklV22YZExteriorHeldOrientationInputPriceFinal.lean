import Suite.FranklV22YZExteriorHeldOrientationInputPriceIdentity
import Suite.FranklV22YZExteriorHeldOrientationPhysicalInputKLBudget
import Suite.FranklV22YZExteriorHeldOrientationUnrestricted

namespace FranklV22YZExteriorHeldReference
open Finset Real FranklV22YZEndpointGibbs FranklV22YZReceiptFuture
open scoped BigOperators
open Classical
variable {I A B : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype B] [DecidableEq B]

theorem push_pointwise_product_referenceD (f : I→A→B) (q : I→A→ℝ) (y : I→B) :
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
theorem product_own_marginal_KL_is_TCD [DecidableEq I] [DecidableEq A]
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
#print axioms FranklV22YZExteriorHeldReference.product_own_marginal_KL_is_TCD


namespace FranklV22YZExteriorHeldReference
open Finset Real FranklV22YZEndpointGibbs FranklV22YZEndpointSharpActual
open FranklV22YZLateS30LiteralPrefix
open scoped BigOperators
open Classical
variable {A B I : Type*} [Fintype A] [Fintype B] [Fintype I] [DecidableEq I]

theorem push_independent_pairD [DecidableEq B] (f : A→B) (p : A→ℝ) :
    push (fun z : A×A=>(f z.1,f z.2)) (fun z=>p z.1*p z.2)=fun y=>push f p y.1*push f p y.2 := by
  classical
  funext y
  unfold push
  simp only [sum_filter]
  rw [Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  by_cases A : f a=y.1 <;> by_cases B : f b=y.2 <;> simp [Prod.ext_iff,A,B]

theorem independent_pair_KL_twoD (p q : A→ℝ)
    (P0 : ∀ a,0≤p a) (P1 : ∑ a,p a=1) (Q : ∀ a,0<q a) :
    KL (fun z : A×A=>p z.1*p z.2) (fun z=>q z.1*q z.2)=2*KL p q := by
  let f := fun a=>p a*(log (p a)-log (q a))
  unfold KL
  rw [Fintype.sum_prod_type]
  have X (a b) : (p a*p b)*(log (p a*p b)-log (q a*q b))=p b*f a+p a*f b := by
    rcases eq_or_lt_of_le (P0 a) with Z|Z
    · simp [←Z,f]
    rcases eq_or_lt_of_le (P0 b) with W|W
    · simp [←W,f]
    · rw [log_mul Z.ne' W.ne',log_mul (Q a).ne' (Q b).ne']
      unfold f
      ring
  simp_rw [X,sum_add_distrib,←sum_mul]
  have Y : ∀ a : A, (∑ b : A, p a * f b) = p a * ∑ b : A,f b :=
    fun a => (mul_sum ..).symm
  simp_rw [Y,←sum_mul,P1,one_mul]
  change (∑ i,f i)+(∑ i,f i)=2*(∑ i,f i)
  ring

noncomputable def originalHighSitePresenceD (p : A→ℝ) (H : A→I→Bool) (i : I) :=
  push (fun a=>H a i) p true

theorem originalHighSiteBernProductD (p : A→ℝ) (p1 : ∑ a,p a=1) (H : A→I→Bool) (i : I) (b : Bool) :
    push (fun w=>w i) (push H p) b = FranklV22YZEndpointBB.om (1-originalHighSitePresenceD p H i) b := by
  rw [push_comp]
  have T := (push_total (fun a=>H a i) p).trans p1
  rw [Fintype.sum_bool] at T
  cases b
  · change push (fun a=>H a i) p false = 1-push (fun a=>H a i) p true
    linarith
  · simp [Function.comp_def,FranklV22YZEndpointBB.om,originalHighSitePresenceD]

theorem originalHighPairProduct_KL_eq_twice_TCD (p : A→ℝ) (p0 : ∀ a,0≤p a)
    (p1 : ∑ a,p a=1) (H : A→I→Bool)
    (In : ∀ i,originalHighSitePresenceD p H i∈Set.Ioo (0:ℝ) 1) :
    let src := push (fun (a : A×A) i=>(H a.1 i,H a.2 i)) (fun a=>p a.1*p a.2)
    let ref := highPairProductReference (originalHighSitePresenceD p H)
    let h := push H p
    KL src ref =2*((∑ i,FranklV22YZEndpointGibbs.H (push (fun w=>w i) h))-FranklV22YZEndpointGibbs.H h) := by
  dsimp only
  let e : ((I→Bool)×(I→Bool))≃(I→Bool×Bool) :=
    { toFun := fun z i=>(z.1 i,z.2 i)
      invFun := fun z=>(fun i=>(z i).1,fun i=>(z i).2)
      left_inv := by intro z; rfl
      right_inv := by intro z; rfl }
  let h := push H p
  let q := fun w : I→Bool=>∏ i,push (fun w=>w i) h (w i)
  let P := originalHighSitePresenceD p H
  have HP : ∀ z,0≤h z := push_nonneg H p p0
  have HT : ∑ z,h z=1 := (push_total H p).trans p1
  have QP : ∀ z,0<q z := by
    intro z
    apply prod_pos
    intro i _
    unfold h
    rw [originalHighSiteBernProductD p p1 H i (z i)]
    cases hZ : z i with
    | false =>
      change 0<1-originalHighSitePresenceD p H i
      linarith [(In i).2]
    | true =>
      change 0<1-(1-originalHighSitePresenceD p H i)
      linarith [(In i).1]
  have Src : push (fun (a : A×A) i=>(H a.1 i,H a.2 i)) (fun a=>p a.1*p a.2)=
      push e (fun a=>h a.1*h a.2) := by
    calc
      _ = push (e ∘ fun a : A×A => (H a.1,H a.2)) (fun a=>p a.1*p a.2) := rfl
      _ = push e (push (fun a : A×A => (H a.1,H a.2)) (fun a=>p a.1*p a.2)) :=
        (push_comp (fun a : A×A => (H a.1,H a.2)) e (fun a=>p a.1*p a.2)).symm
      _ = _ := congrArg (push e) (push_independent_pairD H p)
  have Ref : highPairProductReference P=push e (fun z=>q z.1*q z.2) := by
    funext y
    unfold push
    rw [sum_filter,sum_eq_single (e.symm y)]
    · simp only [Equiv.apply_symm_apply,if_true]
      unfold highPairProductReference q
      rw [←Finset.prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      change Q (1-P i) (1-P i) (y i)=push (fun w=>w i) (push H p) (y i).1*push (fun w=>w i) (push H p) (y i).2
      rw [originalHighSiteBernProductD p p1,originalHighSiteBernProductD p p1]
      rfl
    · intro a _ E
      have A : e a≠y := fun Z=>E (e.injective (Z.trans (e.apply_symm_apply y).symm))
      simp [A]
    · simp
  rw [Src,Ref,held_kl_injective_push e e.injective,independent_pair_KL_twoD h q HP HT QP]
  rw [product_own_marginal_KL_is_TCD h HP]

theorem originalHighCountProduct_KL_eq_TCD (p : A→ℝ) (p0 : ∀ a,0≤p a)
    (p1 : ∑ a,p a=1) (H : A→I→Bool) :
    let src := push (fun (a : A×A) i=>(H a.1 i,H a.2 i)) (fun a=>p a.1*p a.2)
    let ref := highPairProductReference (originalHighSitePresenceD p H)
    let k := push pairCountWord src
    KL k (push pairCountWord ref) =
      (∑ i,FranklV22YZEndpointGibbs.H (push (fun w=>w i) k))-FranklV22YZEndpointGibbs.H k := by
  dsimp only
  let pp := fun a : A×A=>p a.1*p a.2
  let hb := fun (a : A×A) i=>(H a.1 i,H a.2 i)
  let src := push hb pp
  let R := fun i=>Q (1-originalHighSitePresenceD p H i) (1-originalHighSitePresenceD p H i)
  let ref := highPairProductReference (originalHighSitePresenceD p H)
  let k := push pairCountWord src
  let f := fun b : Bool×Bool=>countBit b.1 b.2
  have One (i : I) : push (fun z=>z i) src=R i := by
    unfold src
    rw [push_comp]
    change push (fun a : A×A=>(H a.1 i,H a.2 i)) (fun a=>p a.1*p a.2)=R i
    trans (fun y : Bool×Bool=>push (fun a=>H a i) p y.1 * push (fun a=>H a i) p y.2)
    · exact push_independent_pairD (fun a=>H a i) p
    funext y
    have F (b : Bool) : push (fun a=>H a i) p b =
        FranklV22YZEndpointBB.om (1-originalHighSitePresenceD p H i) b := by
      have E := originalHighSiteBernProductD p p1 H i b
      rw [push_comp] at E
      exact E
    rw [F,F]
    rfl
  have OneC (i : I) : push (fun z=>z i) k=push f (R i) := by
    unfold k
    calc
      push (fun z => z i) (push pairCountWord src) = push ((fun z => z i) ∘ pairCountWord) src := push_comp ..
      _ = push (f ∘ fun z => z i) src := rfl
      _ = push f (push (fun z=>z i) src) := (push_comp ..).symm
      _ = push f (R i) := by rw [One i]
  have Eq : push pairCountWord ref=(fun y=>∏ i,push (fun z=>z i) k (y i)) := by
    funext y
    calc
      _ = ∏ i,push f (R i) (y i) := push_pointwise_product_referenceD (fun _ : I=>f) R y
      _ = _ := by simp_rw [OneC]
  change KL k (push pairCountWord ref)=_
  have PP : ∀ a,0≤pp a := fun a=>mul_nonneg (p0 a.1) (p0 a.2)
  have S : ∀ a,0≤src a := push_nonneg hb pp PP
  have K : ∀ a,0≤k a := push_nonneg pairCountWord src S
  calc
    _ = KL k (fun y=>∏ i,push (fun z=>z i) k (y i)) := congrArg (KL k) Eq
    _ = _ := product_own_marginal_KL_is_TCD k K

end FranklV22YZExteriorHeldReference


namespace FranklV22YZExteriorHeldReference
open Finset FranklV22YZLateS30LiteralPrefix FranklV22YZEndpointGibbs
open FranklV22YZExteriorLiteralConditionalCategory FranklV22YZExteriorHistoricalSeed
open FranklV22YZExteriorReturnedPoolProjection FranklV22YZExteriorActualMarkedReceiptTower
open FranklV22YZExteriorS4JPre FranklV22YZReceiptFuture
open scoped BigOperators
open Classical
variable {A : Type*} [Fintype A]

theorem actual_held_fibre_input_price {M N j : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (df : (A×A)×(Fin j→A×A))
    (P : ∀ i,originalHighSitePresence p H i∈Set.Ioo (0:ℝ) 1) :
    let w := retainedSourceAndReturns p d H X j
    let o := actualSourceHighCount H ∘ Prod.fst
    let b := actualHighPairs (j:=j) H
    let src := originalHighPairLaw p H
    let h := push H p
    let k := push pairCountWord src
    let C_h := (∑ i,FranklV22YZEndpointGibbs.H (push (fun z=>z i) h))-FranklV22YZEndpointGibbs.H h
    let D_K := (∑ i,FranklV22YZEndpointGibbs.H (push (fun z=>z i) k))-FranklV22YZEndpointGibbs.H k
    (∑ v,commonMass w o v*KL (actualHeldHighLaw p d H X v df)
        (heldReturnReference j (originalHighSitePresence p H) v (fun _=>(false,false))))=
      conditionalTC w b o+(j:ℝ)*(2*C_h-D_K) := by
  dsimp only
  let w := retainedSourceAndReturns p d H X j
  let o := actualSourceHighCount H ∘ (Prod.fst : (A×A)×(Fin j→A×A)→A×A)
  let r := originalHighSitePresence p H
  let dRef : Fin M→Bool×Bool := fun _=>(false,false)
  have W := retained_original_and_returns_normalized p p0 p1 d H X j
  have E (v) : commonMass w o v*KL (actualHeldHighLaw p d H X v df) (heldReturnReference j r v dRef) =
      commonMass w o v*KL (categoryLaw w o df (actualHighPairs H) v)
        (fun z=>∏ i,commonLaw (highPairProductReference r) pairCountWord dRef v (z i)) := by
    rcases eq_or_lt_of_le ((common_law_exact_factor w o df W.1 W.2).1 v) with Z|Z
    · simp only [←Z,zero_mul]
    · exact congrArg (fun k=>commonMass w o v*k) (actual_held_high_KL_unrestricted p p0 p1 d H X v df Z r P dRef)
  calc
    _ = ∑ v,commonMass w o v*KL (categoryLaw w o df (actualHighPairs H) v)
        (fun z=>∏ i,commonLaw (highPairProductReference r) pairCountWord dRef v (z i)) :=
      sum_congr rfl (fun v _=>E v)
    _ = _ := by
      have B := actual_original_held_return_input_KL p p0 p1 d H X df r P
      have PH := originalHighPairProduct_KL_eq_twice_TCD p p0 p1 H P
      have PC := originalHighCountProduct_KL_eq_TCD p p0 p1 H
      exact B.trans (congrArg (fun t : ℝ=>conditionalTC w (actualHighPairs H) o+(j:ℝ)*t)
        (congrArg₂ (fun a b : ℝ=>a-b) PH PC))

end FranklV22YZExteriorHeldReference
#print axioms FranklV22YZExteriorHeldReference.actual_held_fibre_input_price

