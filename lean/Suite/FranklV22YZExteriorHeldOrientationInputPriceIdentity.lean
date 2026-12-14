import Suite.FranklV22YZExteriorHeldOrientationEntropyReference
import Suite.FranklV22YZExteriorHeldOrientationKLReindex

namespace FranklV22YZExteriorHeldReference
open Finset Real FranklV22YZEndpointGibbs FranklV22YZEndpointSharpActual
open FranklV22YZLateS30LiteralPrefix
open scoped BigOperators
open Classical
variable {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]

theorem push_independent_pair [DecidableEq B] (f : A→B) (p : A→ℝ) :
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

theorem independent_pair_KL_two (p q : A→ℝ)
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

noncomputable def originalHighSitePresence (p : A→ℝ) (H : A→I→Bool) (i : I) :=
  push (fun a=>H a i) p true

theorem originalHighSiteBernProduct (p : A→ℝ) (p1 : ∑ a,p a=1) (H : A→I→Bool) (i : I) (b : Bool) :
    push (fun w=>w i) (push H p) b = FranklV22YZEndpointBB.om (1-originalHighSitePresence p H i) b := by
  rw [push_comp]
  have T := (push_total (fun a=>H a i) p).trans p1
  rw [Fintype.sum_bool] at T
  cases b
  · change push (fun a=>H a i) p false = 1-push (fun a=>H a i) p true
    linarith
  · simp [Function.comp_def,FranklV22YZEndpointBB.om,originalHighSitePresence]

theorem originalHighPairProduct_KL_eq_twice_TC (p : A→ℝ) (p0 : ∀ a,0≤p a)
    (p1 : ∑ a,p a=1) (H : A→I→Bool)
    (In : ∀ i,originalHighSitePresence p H i∈Set.Ioo (0:ℝ) 1) :
    let src := push (fun (a : A×A) i=>(H a.1 i,H a.2 i)) (fun a=>p a.1*p a.2)
    let ref := highPairProductReference (originalHighSitePresence p H)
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
  let P := originalHighSitePresence p H
  have HP : ∀ z,0≤h z := push_nonneg H p p0
  have HT : ∑ z,h z=1 := (push_total H p).trans p1
  have QP : ∀ z,0<q z := by
    intro z
    apply prod_pos
    intro i _
    unfold h
    rw [originalHighSiteBernProduct p p1 H i (z i)]
    cases hZ : z i with
    | false =>
      change 0<1-originalHighSitePresence p H i
      linarith [(In i).2]
    | true =>
      change 0<1-(1-originalHighSitePresence p H i)
      linarith [(In i).1]
  have Src : push (fun (a : A×A) i=>(H a.1 i,H a.2 i)) (fun a=>p a.1*p a.2)=
      push e (fun a=>h a.1*h a.2) := by
    calc
      _ = push (e ∘ fun a : A×A => (H a.1,H a.2)) (fun a=>p a.1*p a.2) := rfl
      _ = push e (push (fun a : A×A => (H a.1,H a.2)) (fun a=>p a.1*p a.2)) :=
        (push_comp (fun a : A×A => (H a.1,H a.2)) e (fun a=>p a.1*p a.2)).symm
      _ = _ := congrArg (push e) (push_independent_pair H p)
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
      rw [originalHighSiteBernProduct p p1,originalHighSiteBernProduct p p1]
      rfl
    · intro a _ E
      have A : e a≠y := fun Z=>E (e.injective (Z.trans (e.apply_symm_apply y).symm))
      simp [A]
    · simp
  rw [Src,Ref,held_kl_injective_push e e.injective,independent_pair_KL_two h q HP HT QP]
  rw [product_own_marginal_KL_is_TC h HP]

theorem originalHighCountProduct_KL_eq_TC (p : A→ℝ) (p0 : ∀ a,0≤p a)
    (p1 : ∑ a,p a=1) (H : A→I→Bool) :
    let src := push (fun (a : A×A) i=>(H a.1 i,H a.2 i)) (fun a=>p a.1*p a.2)
    let ref := highPairProductReference (originalHighSitePresence p H)
    let k := push pairCountWord src
    KL k (push pairCountWord ref) =
      (∑ i,FranklV22YZEndpointGibbs.H (push (fun w=>w i) k))-FranklV22YZEndpointGibbs.H k := by
  dsimp only
  let pp := fun a : A×A=>p a.1*p a.2
  let hb := fun (a : A×A) i=>(H a.1 i,H a.2 i)
  let src := push hb pp
  let R := fun i=>Q (1-originalHighSitePresence p H i) (1-originalHighSitePresence p H i)
  let ref := highPairProductReference (originalHighSitePresence p H)
  let k := push pairCountWord src
  let f := fun b : Bool×Bool=>countBit b.1 b.2
  have One (i : I) : push (fun z=>z i) src=R i := by
    unfold src
    rw [push_comp]
    change push (fun a : A×A=>(H a.1 i,H a.2 i)) (fun a=>p a.1*p a.2)=R i
    trans (fun y : Bool×Bool=>push (fun a=>H a i) p y.1 * push (fun a=>H a i) p y.2)
    · exact push_independent_pair (fun a=>H a i) p
    funext y
    have F (b : Bool) : push (fun a=>H a i) p b =
        FranklV22YZEndpointBB.om (1-originalHighSitePresence p H i) b := by
      have E := originalHighSiteBernProduct p p1 H i b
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
      _ = ∏ i,push f (R i) (y i) := push_pointwise_product_reference (fun _ : I=>f) R y
      _ = _ := by simp_rw [OneC]
  change KL k (push pairCountWord ref)=_
  have PP : ∀ a,0≤pp a := fun a=>mul_nonneg (p0 a.1) (p0 a.2)
  have S : ∀ a,0≤src a := push_nonneg hb pp PP
  have K : ∀ a,0≤k a := push_nonneg pairCountWord src S
  calc
    _ = KL k (fun y=>∏ i,push (fun z=>z i) k (y i)) := congrArg (KL k) Eq
    _ = _ := product_own_marginal_KL_is_TC k K

end FranklV22YZExteriorHeldReference
#print axioms FranklV22YZExteriorHeldReference.originalHighPairProduct_KL_eq_twice_TC
#print axioms FranklV22YZExteriorHeldReference.originalHighCountProduct_KL_eq_TC

