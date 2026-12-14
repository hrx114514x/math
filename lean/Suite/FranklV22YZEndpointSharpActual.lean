import Suite.FranklV22YZEndpointCompact
import Suite.FranklV22ThreeCopyTensorKL
import Suite.FranklV22YZReferenceCount
open scoped BigOperators
namespace FranklV22YZEndpointGibbs
open Real Finset FranklV22ThreeCopyKLGroup FranklV22YZReferenceCount
noncomputable def E {A : Type*} [Fintype A] (p f : A→ℝ) := ∑ a,p a*f a
noncomputable def KL {A : Type*} [Fintype A] (p q : A→ℝ) :=
  ∑ i,p i*(log (p i)-log (q i))
noncomputable def Z {A : Type*} [Fintype A] (q f : A→ℝ) := ∑ a,q a*exp (f a)
theorem KL_pos {A : Type*} [Fintype A] (p q : A→ℝ)
    (hp : ∀ i,0≤p i) (hs : ∑ i,p i=1) (hq : ∀ i,0<q i) (ht : ∑ i,q i=1) : 0≤KL p q := by
  have H := kl_group univ p q (fun i _ => hp i) (fun i _ => hq i) (by rw [ht]; norm_num)
  rw [hs,ht] at H
  rw [show term 1 1=0 by norm_num [term]] at H
  unfold KL
  exact H.trans_eq (sum_congr rfl (fun i _ => by rw [term_log (hp i) (hq i),mul_sub]))
theorem log_moment_bound {A : Type*} [Fintype A] (p q f : A→ℝ)
    (hp : ∀ i,0≤p i) (hs : ∑ i,p i=1) (hq : ∀ i,0<q i) :
    E p f ≤ log (Z q f)+KL p q := by
  let z := Z q f
  have nz : 0<z := by
    have hne : (univ : Finset A).Nonempty := by
      by_contra H
      have H' := not_nonempty_iff_eq_empty.mp H
      rw [H',sum_empty] at hs
      norm_num at hs
    exact sum_pos (fun i _ => mul_pos (hq i) (exp_pos _)) hne
  let u : A→ℝ := fun i => q i*exp (f i)/z
  have hu : ∀ i,0<u i := fun i => div_pos (mul_pos (hq i) (exp_pos _)) nz
  have ht : ∑ i,u i=1 := by unfold u; rw [←sum_div]; exact div_self nz.ne'
  have H := actual_count_gibbs p q (fun i => exp (f i)) z nz hs (fun i _ => hq i) (fun _ _ => exp_pos _)
  simp only [log_exp] at H
  have T := KL_pos p u hp hs hu ht
  change E p f = log z+KL p q-KL p u at H
  linarith only [H,T]

theorem choice_to_paid {A T : Type*} [Fintype A] [Fintype T]
    (p q : A→ℝ) (f : T→A→ℝ) (ref : T) (psi C : ℝ)
    (hp : ∀ i,0≤p i) (hs : ∑ i,p i=1) (hq : ∀ i,0<q i)
    (hAlt : ∃ t,E p (f t)≤psi+KL p q)
    (hC : ∀ t, log (Z q (fun i => f ref i-f t i))≤C) :
    E p (f ref)-C≤psi+2*KL p q := by
  obtain ⟨t,ht⟩ := hAlt
  have H := (log_moment_bound p q (fun i => f ref i-f t i) hp hs hq).trans
    (add_le_add_right (hC t) _)
  unfold E at *
  simp_rw [mul_sub] at H
  rw [sum_sub_distrib] at H
  linarith only [H,ht]
theorem sharp_mixture_endpoint {A T K : Type*} [Fintype A] [Fintype T] [Fintype K]
    (q : A→ℝ) (p : K→A→ℝ) (w ψ R : K→ℝ) (f : T→A→ℝ) (ref : T) (C : ℝ)
    (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1)
    (hp : ∀ j i,0≤p j i) (hs : ∀ j, ∑ i,p j i=1) (hq : ∀ i,0<q i)
    (hb : ∀ i,∑ j,w j*p j i=q i)
    (hAlt : ∀ j,∃ t,E (p j) (f t)≤ψ j+KL (p j) q)
    (hC : ∀ t, log (Z q (fun i => f ref i-f t i))≤C)
    (hR : ∀ j,0≤R j) :
    E q (f ref)-C≤∑ j,w j*(ψ j+R j+2*KL (p j) q) := by
  have B : ∑ j,w j*E (p j) (f ref)=E q (f ref) := by
    simp_rw [E,mul_sum,←mul_assoc]
    rw [sum_comm]
    simp_rw [←sum_mul,hb]
  calc
    _ = ∑ j,w j*(E (p j) (f ref)-C) := by simp_rw [mul_sub]; rw [sum_sub_distrib,B,←sum_mul,hW,one_mul]
    _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      ((choice_to_paid _ _ f ref _ _ (hp j) (hs j) hq (hAlt j) hC).trans (by linarith [hR j])) (hw j)
#print axioms sharp_mixture_endpoint
end FranklV22YZEndpointGibbs
namespace FranklV22YZEndpointGibbs
open Real Finset
structure TwoByTwo where
  a₁ : ℝ
  a₂ : ℝ
  b₁ : ℝ
  b₂ : ℝ
def TwoByTwo.select (v : TwoByTwo) (t : Bool×Bool) : ℝ :=
  (if t.1 then v.a₁ else v.b₁)+(if t.2 then v.a₂ else v.b₂)
def TwoByTwo.low (v : TwoByTwo) : ℝ := min v.a₁ v.b₁+min v.a₂ v.b₂
theorem exact_entropy_switch_min (ent ev : TwoByTwo) (D dT d1 d2 c1 c2 : ℝ)
    (hA1 : ev.a₁ = ent.a₁ + dT - c2)
    (hB1 : ev.b₁ = ent.b₁ + d1 - c2)
    (hA2 : ev.a₂ = ent.a₂ + dT - c1)
    (hB2 : ev.b₂ = ent.b₂ + d2 - c1)
    (hT1 : dT≤d1+c1) (hT2 : dT≤d2+c2)
    (hc1 : 0≤c1) (hc2 : 0≤c2) (hD : d1+d2≤D) :
    ∃ t, ev.select t≤ent.low+D := by
  let t : Bool×Bool := (decide (ent.a₁≤ent.b₁),decide (ent.a₂≤ent.b₂))
  have H (b₁ b₂ : Bool) : ev.select (b₁,b₂) ≤ ent.select (b₁,b₂)+D := by
    cases b₁ <;> cases b₂ <;> simp [TwoByTwo.select,hA1,hA2,hB1,hB2] <;> linarith only [hT1,hT2,hc1,hc2,hD]
  refine ⟨t,(H t.1 t.2).trans_eq ?_⟩
  unfold t TwoByTwo.select TwoByTwo.low
  by_cases A : ent.a₁≤ent.b₁ <;> by_cases B : ent.a₂≤ent.b₂ <;> simp [A,B,min_def]
#print axioms exact_entropy_switch_min
end FranklV22YZEndpointGibbs
namespace FranklV22YZEndpointGibbs
open Real Finset FranklV22ThreeCopyKLGroup
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
noncomputable def push (f : A→B) (p : A→ℝ) (b : B) :=
  ∑ i∈univ.filter (fun a=>f a=b),p i
theorem push_exp (f : A→B) (p : A→ℝ) (g : B→ℝ) :
    E (push f p) g=E p (g ∘ f) := by
  simp only [E,push,sum_filter,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp
theorem push_kl (f : A→B) (p q : A→ℝ) (hp : ∀ i,0≤p i)
    (hq : ∀ i,p i>0 → q i>0) (hqn : ∀ i,0≤q i) :
    KL (push f p) (push f q)≤KL p q := by
  classical
  have C (i : A) : p i*(log (p i)-log (q i))=term (p i) (q i) := by
    rcases eq_or_lt_of_le (hp i) with H|H
    · simp [←H,term]
    · rw [term_log H.le (hq i H),mul_sub]
  have CQ (b : B) : (push f p b)*(log (push f p b)-log (push f q b))≤
      ∑ i∈univ.filter (fun i => f i=b),term (p i) (q i) := by
    let S := (univ.filter (fun i => f i=b))
    let U := S.filter (fun i => 0<q i)
    have z (i : A) (_ : i∈S) (hi : ¬0<q i) : p i=0 :=
      le_antisymm (le_of_not_gt (fun H=>hi (hq i H))) (hp i)
    have P : ∑ i∈U,p i=∑ i∈S,p i :=
      sum_filter_of_ne (fun i hi h => of_not_not (fun H => h (z i hi H)))
    have Q : ∑ i∈U,q i=∑ i∈S,q i :=
      sum_filter_of_ne (fun i _ h=>lt_of_le_of_ne (hqn i) (Ne.symm h))
    by_cases F : U.Nonempty
    · have hQt : 0<∑ i∈U,q i :=
        sum_pos (fun i hi => (mem_filter.mp hi).2) F
      have W := kl_group U p q (fun i _ => hp i) (fun i hi => (mem_filter.mp hi).2) hQt
      rw [P,Q] at W
      rw [Q] at hQt
      have V : ∑ i∈U,term (p i) (q i)=∑ i∈S,term (p i) (q i) :=
        sum_filter_of_ne (fun i hi h => of_not_not (fun H=>h (by simp [z i hi H,term])))
      rw [V] at W
      change (∑ i∈S,p i)*(log (∑ i∈S,p i)-log (∑ i∈S,q i))≤_
      rw [mul_sub,←term_log (sum_nonneg (fun i _=>hp i)) hQt]
      exact W
    · have H := not_nonempty_iff_eq_empty.mp F
      rw [H,sum_empty] at P
      change (∑ i∈S,p i)*_≤∑ i∈S,term (p i) (q i)
      rw [←P,zero_mul]
      have Z : ∑ i∈S,term (p i) (q i)=0 := by
        apply sum_eq_zero
        intro i hi
        have F' : ¬0<q i := fun X=>F ⟨i,mem_filter.mpr ⟨hi,X⟩⟩
        simp [term,z i hi F']
      rw [Z]
  unfold KL
  calc
    _ ≤ ∑ b,∑ i∈univ.filter (fun i => f i=b),term (p i) (q i) :=
      sum_le_sum (fun b _ => CQ b)
    _ = _ := by
      simp only [sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      simp [C]
#print axioms push_kl
end FranklV22YZEndpointGibbs
namespace FranklV22YZEndpointGibbs
open Real Finset
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C]
theorem push_comp (f : A→B) (g : B→C) (p : A→ℝ) :
    push g (push f p)=push (g ∘ f) p := by
  funext c
  have H := push_exp f p (fun b => if g b=c then (1:ℝ) else 0)
  simpa only [E,mul_ite,mul_one,mul_zero,←sum_filter,push,Function.comp_def] using H
theorem push_nonneg (f : A→B) (p : A→ℝ) (hp : ∀ i,0≤p i) (b : B) :
    0≤push f p b := sum_nonneg (fun i _=>hp i)
theorem push_supported (f : A→B) (p q : A→ℝ) (hp : ∀ i,0≤p i) (hq : ∀ i,0≤q i)
    (hS : ∀ i,0<p i → 0<q i) (b : B) (hb : 0<push f p b) : 0<push f q b := by
  classical
  by_contra! R
  let S := univ.filter (fun i=>f i=b)
  have hq0 (i : A) (hi : i∈S) : q i=0 := by
    have T : q i≤∑ i∈S,q i:=single_le_sum (fun i _=>hq i) hi
    exact le_antisymm (T.trans R) (hq i)
  have H : (∑ i∈S,p i)=0 := by
    apply sum_eq_zero
    intro i hi
    by_contra h
    have H := hS i (lt_of_le_of_ne (hp i) (Ne.symm h))
    rw [hq0 i hi] at H
    exact (lt_irrefl _ H)
  change 0 < ∑ i∈S,p i at hb
  rw [H] at hb
  exact (lt_irrefl _ hb)

theorem push_coarser_kl (f : A→B) (g : B→C) (p q : A→ℝ)
    (hp : ∀ i,0≤p i) (hq : ∀ i,0≤q i) (hS : ∀ i,0<p i → 0<q i) :
    KL (push (g ∘ f) p) (push (g ∘ f) q)≤KL (push f p) (push f q) := by
  rw [←push_comp,←push_comp]
  exact push_kl g _ _ (push_nonneg f p hp) (push_supported f p q hp hq hS) (push_nonneg f q hq)

noncomputable def H {A : Type*} [Fintype A] (p : A→ℝ) := -E p (fun i=>log (p i))
theorem CE_as_H_and_KL {A : Type*} [Fintype A] (p q : A→ℝ) :
    -E p (fun i=>log (q i)) = H p+KL p q := by
  unfold H KL E
  simp_rw [mul_sub]
  rw [sum_sub_distrib]
  ring

theorem entropy_choice_correction {D : Type*} [Fintype D] [DecidableEq D] (b : A→B) (j : A→C) (v : A→D) (p q : A→ℝ)
    (r : A→ℝ)
    (hc : ∀ i,r i=log (push j q (j i))-log (push b q (b i))-log (push v q (v i))) :
    E p r = H (push v p)-H (push j p)+H (push b p)
      +KL (push v p) (push v q)-KL (push j p) (push j q)+KL (push b p) (push b q) := by
  have B := push_exp b p (fun i=>log (push b q i))
  have J := push_exp j p (fun i=>log (push j q i))
  have V := push_exp v p (fun i=>log (push v q i))
  have C₁ := CE_as_H_and_KL (push b p) (push b q)
  have C₂ := CE_as_H_and_KL (push j p) (push j q)
  have C₃ := CE_as_H_and_KL (push v p) (push v q)
  unfold E at B J V C₁ C₂ C₃ ⊢
  simp only [Function.comp_apply] at B J V
  simp_rw [hc,mul_sub,sum_sub_distrib]
  linarith only [B,J,V,C₁,C₂,C₃]
#print axioms push_coarser_kl
#print axioms entropy_choice_correction
end FranklV22YZEndpointGibbs
namespace FranklV22YZEndpointGibbs
open Real Finset FranklV10ShiftCrossEntropy
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
theorem push_total (f : A→B) (p : A→ℝ) : ∑ i,push f p i=∑ i,p i := by
  simpa only [E,mul_one,Function.comp_def] using push_exp f p (fun _=>1)

theorem pair_cross (p : A×B→ℝ) (u : A→ℝ) (v : B→ℝ)
    (hu : ∀ i,p i≠0 → u i.1≠0) (hv : ∀ i,p i≠0 → v i.2≠0) :
    E p (fun i=>log (u i.1*v i.2)) =
      E (push Prod.fst p) (fun a=>log (u a))+E (push Prod.snd p) (fun b=>log (v b)) := by
  rw [push_exp, push_exp]
  unfold E
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases I : p i=0
  · simp [I]
  · change p i*log (u i.1*v i.2)=p i*log (u i.1)+p i*log (v i.2)
    rw [log_mul (hu i I) (hv i I),mul_add]

theorem pair_entropy_bound (p : A×B→ℝ) (hp : ∀ i,0≤p i) (hs : ∑ i,p i=1) :
    H p≤H (push Prod.fst p)+H (push Prod.snd p) := by
  let u := push Prod.fst p
  let v := push Prod.snd p
  have hn (i : A×B) : p i≤u i.1 ∧ p i≤v i.2 :=
    ⟨single_le_sum (fun j _=>hp j) (by simp), single_le_sum (fun j _=>hp j) (by simp)⟩
  have hu := push_nonneg Prod.fst p hp
  have hv := push_nonneg Prod.snd p hp
  have hu1 : ∑ i,u i=1 := (push_total Prod.fst p).trans hs
  have hv1 : ∑ i,v i=1 := (push_total Prod.snd p).trans hs
  have hj : ∑ i:A×B,u i.1*v i.2=1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [←mul_sum,hv1,mul_one]
    exact hu1
  have T := finite_cross_entropy_dominates (univ : Finset (A×B)) p
    (fun i=>u i.1*v i.2) (fun i _=>hp i) (fun i _=>mul_nonneg (hu i.1) (hv i.2)) hs hj
    (fun i _ hi => mul_pos (hi.trans_le (hn i).1) (hi.trans_le (hn i).2))
  have C := pair_cross p u v
    (fun i I=>(lt_of_le_of_ne (hp i) (Ne.symm I)|>.trans_le (hn i).1).ne')
    (fun i I=>(lt_of_le_of_ne (hp i) (Ne.symm I)|>.trans_le (hn i).2).ne')
  unfold H E at C ⊢
  unfold FranklV10Coupling.entropyTerm at T
  simp_rw [sum_neg_distrib] at T
  linarith only [T,C]

theorem pairs_KL_budget (p : A×B→ℝ) (u : A→ℝ) (v : B→ℝ)
    (hp : ∀ i,0≤p i) (hs : ∑ i,p i=1) (hu : ∀ i,0<u i) (hv : ∀ i,0<v i)
    (hu1 : ∑ i,u i=1) (hv1 : ∑ i,v i=1) :
    let q : A×B→ℝ := fun i=>u i.1*v i.2
    KL (push Prod.fst p) (push Prod.fst q)+KL (push Prod.snd p) (push Prod.snd q)≤KL p q := by
  dsimp only
  let q : A×B→ℝ := fun i=>u i.1*v i.2
  have Q₁ : push Prod.fst q=u := by
    funext a
    simp only [push, sum_filter,q,Fintype.sum_prod_type]
    calc
      _ = ∑ a', if a'=a then u a' else 0 := by
        apply sum_congr rfl
        intro x _
        by_cases X : x=a <;> simp [X,←mul_sum,hv1]
      _ = _ := by simp
  have Q₂ : push Prod.snd q=v := by
    funext b
    simp only [push,sum_filter,q,Fintype.sum_prod_type]
    calc
      _ = ∑ a,u a*v b := by
        apply sum_congr rfl
        intro x _
        simp
      _ = _ := by rw [←sum_mul,hu1,one_mul]
  change KL (push Prod.fst p) (push Prod.fst q)+KL (push Prod.snd p) (push Prod.snd q)≤KL p q
  rw [Q₁,Q₂]
  have H := pair_entropy_bound p hp hs
  have C := pair_cross p u v (fun i _=>(hu i.1).ne') (fun i _=>(hv i.2).ne')
  have C₁ := CE_as_H_and_KL (push Prod.fst p) u
  have C₂ := CE_as_H_and_KL (push Prod.snd p) v
  have C₀ := CE_as_H_and_KL p q
  change E p (fun i=>log (q i)) = _ at C
  linarith only [H,C,C₁,C₂,C₀]
#print axioms pairs_KL_budget
end FranklV22YZEndpointGibbs
namespace FranklV22YZEndpointGibbs
open Real Finset
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
theorem entropy_push_le (f : A→B) (p : A→ℝ) (hp : ∀ i,0≤p i) :
    H (push f p)≤H p := by
  unfold H
  rw [push_exp]
  apply neg_le_neg
  unfold E
  apply sum_le_sum
  intro i _
  rcases eq_or_lt_of_le (hp i) with I|I
  · simp [←I]
  · have T : p i≤push f p (f i) := single_le_sum (fun j _=>hp j) (by simp)
    exact mul_le_mul_of_nonneg_left (log_le_log I T) I.le
end FranklV22YZEndpointGibbs
namespace FranklV22YZEndpointGibbs
open Real Finset
theorem KL_supported_nonneg {A : Type*} [Fintype A] (p q : A→ℝ)
    (hp : ∀ i,0≤p i) (hP : ∑ i,p i=1)
    (hq : ∀ i,0≤q i) (hQ : ∑ i,q i=1)
    (hS : ∀ i,0<p i → 0<q i) : 0≤KL p q := by
  let f : A→Unit := fun _=>()
  have H := push_kl f p q hp hS hq
  have P : push f p ()=1 := by simp [push,f,hP]
  have Q : push f q ()=1 := by simp [push,f,hQ]
  unfold KL at H ⊢
  simpa [Fintype.sum_unique,P,Q] using H
#print axioms KL_supported_nonneg
end FranklV22YZEndpointGibbs
namespace FranklV22YZEndpointSharpActual
open Real Set Finset FranklV22YZEndpointBB FranklV22YZEndpointGibbs
open FranklV22YZEndpointCompact
abbrev AB := Bool×Bool
def U : AB→Bool := fun i=>i.1 || i.2
def F : AB→Bool := Prod.fst
def S : AB→Bool := Prod.snd
def J₁ : AB→AB := fun i=>(U i,F i)
def J₂ : AB→AB := fun i=>(U i,S i)
noncomputable def Q (x y : ℝ) : AB→ℝ := fun i=>q x y i.1 i.2
theorem total_om (x : ℝ) : ∑ i:Bool,om x i=1 := by simp [om,Fintype.sum_bool]
theorem om_pos (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) (i : Bool) : 0<om x i := by
  cases i <;> simp [om,hx.1,sub_pos.mpr hx.2]
theorem Q_positive (x y : ℝ) (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) (i : AB) :
    0<Q x y i := mul_pos (om_pos x hx i.1) (om_pos y hy i.2)
theorem Q_total (x y : ℝ) : ∑ i,Q x y i=1 := by
  unfold Q q
  rw [Fintype.sum_prod_type]
  simp_rw [←mul_sum,total_om,mul_one]
  exact total_om x
theorem actual_marginal (x y : ℝ) (i : AB) :
    push F (Q x y) (F i)=om x i.1 ∧
    push S (Q x y) (S i)=om y i.2 ∧
    push U (Q x y) (U i)=unionPr x y (U i) ∧
    push J₁ (Q x y) (J₁ i)=om x i.1*condUnion x y i.1 i.2 true ∧
    push J₂ (Q x y) (J₂ i)=om y i.2*condUnion x y i.1 i.2 false := by
  rcases i with ⟨u,v⟩
  cases u <;> cases v <;>
    simp [push,Q,q,U,F,S,J₁,J₂,Fintype.sum_prod_type,Fintype.sum_bool,sum_filter,om,unionPr,condUnion] <;>
    repeat' constructor <;> ring
noncomputable def rawPsi (p : AB→ℝ) : ℝ :=
  min (H (push U p)) (H (push F p))-H (push J₂ p)+H (push S p)+
  (min (H (push U p)) (H (push S p))-H (push J₁ p)+H (push F p))
noncomputable def rawR (p q : AB→ℝ) : ℝ :=
  2*KL p q-KL (push J₁ p) (push J₁ q)-KL (push J₂ p) (push J₂ q)+
    KL (push F p) (push F q)+KL (push S p) (push S q)
theorem Q_log_change (x y : ℝ) (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) (i : AB) :
    fA x y i.1 i.2 false=log (push J₂ (Q x y) (J₂ i))-log (push S (Q x y) (S i))-log (push U (Q x y) (U i)) ∧
    fB x y i.1 i.2 false=log (push J₂ (Q x y) (J₂ i))-log (push S (Q x y) (S i))-log (push F (Q x y) (F i)) ∧
    fA x y i.1 i.2 true=log (push J₁ (Q x y) (J₁ i))-log (push F (Q x y) (F i))-log (push U (Q x y) (U i)) ∧
    fB x y i.1 i.2 true=log (push J₁ (Q x y) (J₁ i))-log (push F (Q x y) (F i))-log (push S (Q x y) (S i)) := by
  obtain ⟨A,B,C,D,E'⟩ := actual_marginal x y i
  have P := om_pos x hx i.1
  have R := om_pos y hy i.2
  have H₁ : 0<condUnion x y i.1 i.2 false := by
    unfold condUnion
    simp only [Bool.false_eq_true,if_false]
    split <;> first | exact P | norm_num
  have H₂ : 0<condUnion x y i.1 i.2 true := by
    unfold condUnion
    simp only [if_true]
    split <;> first | exact R | norm_num
  have U₀ : 0<x*y := mul_pos hx.1 hy.1
  have U₁ : 0<1-x*y := by
    have G := mul_lt_mul_of_pos_right hx.2 hy.1
    linarith [hy.2]
  have Upos : 0<unionPr x y (U i) := by
    unfold unionPr
    split <;> assumption
  change 0<unionPr x y (i.1 || i.2) at Upos
  rw [A,B,C,D,E']
  simp only [fA,fB,if_true,if_false,Bool.false_eq_true,U,log_mul P.ne' H₂.ne',log_mul R.ne' H₁.ne']
  rw [log_div H₁.ne' Upos.ne',log_div H₁.ne' P.ne',log_div H₂.ne' Upos.ne',log_div H₂.ne' R.ne']
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem rawR_nonneg (p q : AB→ℝ) (hp : ∀ i,0≤p i) (hP : ∑ i,p i=1) (hq : ∀ i,0<q i) (hQ : ∑ i,q i=1) :
    0≤rawR p q := by
  have S₀ := push_kl J₁ p q hp (fun i _=>hq i) (fun i=>(hq i).le)
  have S₁ := push_kl J₂ p q hp (fun i _=>hq i) (fun i=>(hq i).le)
  have NON (f : AB→Bool) (hf : Function.Surjective f) : 0≤KL (push f p) (push f q) := by
    have P := push_nonneg f p hp
    have Q (b : Bool) : 0<push f q b := by
      obtain ⟨i,hi⟩ := hf b
      exact (hq i).trans_le (single_le_sum (fun j _=>(hq j).le) (by simp [hi]))
    exact KL_pos _ _ P ((push_total f p).trans hP) Q ((push_total f q).trans hQ)
  have fF : Function.Surjective F := fun b=>⟨(b,false),rfl⟩
  have fS : Function.Surjective S := fun b=>⟨(false,b),rfl⟩
  unfold rawR
  linarith only [S₀,S₁,NON F fF,NON S fS]
theorem actual_choice_budget (x y : ℝ) (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1)
    (p : AB→ℝ) (hp : ∀ i,0≤p i) (hs : ∑ i,p i=1) :
    ∃ t : Choices,E p (fun i=>assigned x y i.1 i.2 (true,true) t)≤rawPsi p+KL p (Q x y) := by
  let q := Q x y
  let dT := KL (push U p) (push U q)
  let dF := KL (push F p) (push F q)
  let dS := KL (push S p) (push S q)
  let cF := KL (push J₁ p) (push J₁ q)-dF
  let cS := KL (push J₂ p) (push J₂ q)-dS
  let e : TwoByTwo := ⟨H (push U p)-H (push J₂ p)+H (push S p),
    H (push U p)-H (push J₁ p)+H (push F p),
    H (push F p)-H (push J₂ p)+H (push S p),
    H (push S p)-H (push J₁ p)+H (push F p)⟩
  let v : TwoByTwo := ⟨E p (fun i=>fA x y i.1 i.2 false), E p (fun i=>fA x y i.1 i.2 true),
    E p (fun i=>fB x y i.1 i.2 false), E p (fun i=>fB x y i.1 i.2 true)⟩
  have A₁ := entropy_choice_correction S J₂ U p q _ (fun i=>(Q_log_change x y hx hy i).1)
  have A₂ := entropy_choice_correction F J₁ U p q _ (fun i=>(Q_log_change x y hx hy i).2.2.1)
  have B₁ := entropy_choice_correction S J₂ F p q _ (fun i=>(Q_log_change x y hx hy i).2.1)
  have B₂ := entropy_choice_correction F J₁ S p q _ (fun i=>(Q_log_change x y hx hy i).2.2.2)
  have pos (i : AB) := Q_positive x y hx hy i
  have hqn (i : AB) : 0≤q i := (pos i).le
  have hqs (i : AB) (_ : 0<p i) : 0<q i := pos i
  have T₁ := push_coarser_kl J₁ Prod.fst p q hp hqn hqs
  have T₂ := push_coarser_kl J₂ Prod.fst p q hp hqn hqs
  have C₁ := push_coarser_kl J₁ Prod.snd p q hp hqn hqs
  have C₂ := push_coarser_kl J₂ Prod.snd p q hp hqn hqs
  change dT ≤ _ at T₁ T₂
  change dF ≤ _ at C₁
  change dS ≤ _ at C₂
  have D : dF+dS≤KL p q := pairs_KL_budget p (om x) (om y) hp hs (om_pos x hx) (om_pos y hy)
    (total_om x) (total_om y)
  obtain ⟨t,h⟩ := exact_entropy_switch_min e v (KL p q) dT dF dS cF cS
    (by dsimp [e,v,dT,cS,dS]; linarith only [A₁])
    (by dsimp [e,v,dF,cS,dS]; linarith only [B₁])
    (by dsimp [e,v,dT,cF,dF]; linarith only [A₂])
    (by dsimp [e,v,dS,cF,dF]; linarith only [B₂])
    (by dsimp [cF]; linarith only [T₁])
    (by dsimp [cS]; linarith only [T₂])
    (by dsimp [cF]; linarith only [C₁])
    (by dsimp [cS]; linarith only [C₂]) D
  refine ⟨t,?_⟩
  have low : e.low=rawPsi p := by
    simp only [e,TwoByTwo.low,rawPsi]
    by_cases X : H (push U p)≤H (push F p) <;> by_cases Y : H (push U p)≤H (push S p) <;>
      simp only [min_def] <;> split_ifs <;> linarith
  rw [low] at h
  rcases t with ⟨a,b⟩
  cases a <;> cases b <;>
    simpa [v,TwoByTwo.select,assigned,E,mul_add,sum_add_distrib] using h
#print axioms actual_choice_budget
theorem actual_BB_sharp_mixture {K : Type*} [Fintype K] (x y : ℝ)
    (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1)
    (w : K→ℝ) (p : K→AB→ℝ) (hw : ∀ k,0≤w k) (hW : ∑ k,w k=1)
    (hp : ∀ k i,0≤p k i) (ht : ∀ k,∑ i,p k i=1)
    (hQ : ∀ i,∑ k,w k*p k i=Q x y i) :
    V x y-switchCost (x*y)≤∑ k,w k*(rawPsi (p k)+rawR (p k) (Q x y)+2*KL (p k) (Q x y)) := by
  let f : Choices→AB→ℝ := fun t i=>assigned x y i.1 i.2 (true,true) t
  let q := Q x y
  have C (t : Choices) : log (Z q (fun i=>f (false,false) i-f t i))≤switchCost (x*y) := by
    have E : Z q (fun i=>f (false,false) i-f t i)=switch x y (true,true) (false,false) t := by
      unfold Z switch
      rw [Fintype.sum_prod_type]
      rfl
    rw [E]
    rcases t with ⟨a,b⟩
    rw [switch_BB x y a b hx hy]
    exact bb_cost_dominates x y hx hy a b
  have B : E q (f (false,false))=V x y := by
    rw [←exact_BB_mean x y hx hy]
    unfold E meanBB
    rw [Fintype.sum_prod_type]
    rfl
  rw [←B]
  exact sharp_mixture_endpoint q p w (fun j=>rawPsi (p j)) (fun r=>rawR (p r) q) f (false,false) (switchCost (x*y)) hw hW hp ht
    (Q_positive x y hx hy) hQ (fun j=>actual_choice_budget x y hx hy (p j) (hp j) (ht j)) C
    (fun j=>rawR_nonneg (p j) q (hp j) (ht j) (Q_positive x y hx hy) (Q_total x y))
#print axioms actual_BB_sharp_mixture
theorem rawPsi_nonneg (p : AB→ℝ) (hp : ∀ i,0≤p i) (hs : ∑ i,p i=1) :
    0≤rawPsi p := by
  have A := pair_entropy_bound p hp hs
  change H p ≤ H (push F p)+H (push S p) at A
  have B₁ := (entropy_push_le J₁ p hp).trans A
  have B₂ := (entropy_push_le J₂ p hp).trans A
  have C₁ := pair_entropy_bound (push J₁ p) (push_nonneg J₁ p hp) ((push_total J₁ p).trans hs)
  have C₂ := pair_entropy_bound (push J₂ p) (push_nonneg J₂ p hp) ((push_total J₂ p).trans hs)
  rw [push_comp,push_comp] at C₁ C₂
  change H (push J₁ p) ≤ H (push U p)+H (push F p) at C₁
  change H (push J₂ p) ≤ H (push U p)+H (push S p) at C₂
  unfold rawPsi
  have X : H (push J₂ p)-H (push S p)≤min (H (push U p)) (H (push F p)) :=
    le_min (by linarith only [C₂]) (by linarith only [B₂])
  have Y : H (push J₁ p)-H (push F p)≤min (H (push U p)) (H (push S p)) :=
    le_min (by linarith only [C₁]) (by linarith only [B₁])
  linarith only [X,Y]
#print axioms rawPsi_nonneg

theorem actual_BB_sharp_paid {K : Type*} [Fintype K] (x y : ℝ)
    (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1)
    (w : K→ℝ) (p : K→AB→ℝ) (hw : ∀ k,0≤w k) (hW : ∑ k,w k=1)
    (hp : ∀ k i,0≤p k i) (ht : ∀ k,∑ i,p k i=1)
    (hQ : ∀ i,∑ k,w k*p k i=Q x y i) :
    max 0 (V x y-switchCost (x*y))≤∑ k,w k*(rawPsi (p k)+rawR (p k) (Q x y)+2*KL (p k) (Q x y)) := by
  apply max_le _ (actual_BB_sharp_mixture _ _ hx hy w p hw hW hp ht hQ)
  apply sum_nonneg
  intro k _
  apply mul_nonneg (hw k)
  have A := rawPsi_nonneg (p k) (hp k) (ht k)
  have B := rawR_nonneg (p k) (Q x y) (hp k) (ht k) (Q_positive x y hx hy) (Q_total x y)
  have C := KL_pos (p k) (Q x y) (hp k) (ht k) (Q_positive x y hx hy) (Q_total x y)
  linarith only [A,B,C]
#print axioms actual_BB_sharp_paid
theorem Q_nonneg (x y : ℝ) (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (i : AB) :
    0≤Q x y i := by
  have nn (z : ℝ) (h : z∈Icc (0:ℝ) 1) (b : Bool) : 0≤om z b := by
    cases b <;> simp [om,h.1,sub_nonneg.mpr h.2]
  exact mul_nonneg (nn x hx i.1) (nn y hy i.2)
theorem rawR_nonneg_supported (p q : AB→ℝ) (hp : ∀ i,0≤p i) (hP : ∑ i,p i=1)
    (hq : ∀ i,0≤q i) (hQ : ∑ i,q i=1) (hS : ∀ i,0<p i → 0<q i) :
    0≤rawR p q := by
  have S₀ := push_kl J₁ p q hp hS hq
  have S₁ := push_kl J₂ p q hp hS hq
  have NON (f : AB→Bool) : 0≤KL (push f p) (push f q) :=
    KL_supported_nonneg _ _ (push_nonneg f p hp) ((push_total f p).trans hP)
      (push_nonneg f q hq) ((push_total f q).trans hQ) (push_supported f p q hp hq hS)
  unfold rawR
  linarith only [S₀,S₁,NON F,NON S]
noncomputable def rawMixtureValues (x y : ℝ) : Set ℝ :=
  { z | ∃ (n : ℕ) (w : Fin n→ℝ) (p : Fin n→AB→ℝ),
    (∀ k,0≤w k) ∧ (∑ k,w k=1) ∧ (∀ k i,0≤p k i) ∧ (∀ k,∑ i,p k i=1) ∧
    (∀ i,∑ k,w k*p k i=Q x y i) ∧
    (∀ k i,0<p k i → 0<Q x y i) ∧
    z=∑ k,w k*(rawPsi (p k)+rawR (p k) (Q x y)+2*KL (p k) (Q x y)) }
noncomputable def Jsharp2 (x y : ℝ) : ℝ := sInf (rawMixtureValues x y)
theorem raw_mixtures_nonempty (x y : ℝ) (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) :
    (rawMixtureValues x y).Nonempty := by
  refine ⟨rawPsi (Q x y)+rawR (Q x y) (Q x y)+2*KL (Q x y) (Q x y),
    1,fun _=>1,fun _=>Q x y,?_,?_,?_,?_,?_,?_,?_⟩
  · intro; norm_num
  · simp [Fin.sum_univ_one]
  · intro _ i; exact Q_nonneg x y hx hy i
  · intro; exact Q_total x y
  · intro; simp [Fin.sum_univ_one]
  · intro _ i hi; exact hi
  · simp [Fin.sum_univ_one]
theorem sharp2_dominates_literal_BB (x y : ℝ) (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1) :
    max 0 (V x y-switchCost (x*y))≤Jsharp2 x y := by
  apply le_csInf (raw_mixtures_nonempty _ _ ⟨hx.1.le,hx.2.le⟩ ⟨hy.1.le,hy.2.le⟩)
  rintro z ⟨n,w,p,hw,ht,hp,hpt,hQ,hSup,rfl⟩
  exact actual_BB_sharp_paid _ _ hx hy w p hw ht hp hpt hQ
#print axioms sharp2_dominates_literal_BB
theorem sharp2_nonneg (x y : ℝ) (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) :
    0≤Jsharp2 x y := by
  apply le_csInf (raw_mixtures_nonempty _ _ hx hy)
  rintro z ⟨n,w,p,hw,ht,hp,hpt,hQ,hSup,rfl⟩
  apply sum_nonneg
  intro k _
  apply mul_nonneg (hw k)
  have A := rawPsi_nonneg (p k) (hp k) (hpt k)
  have B := rawR_nonneg_supported (p k) (Q x y) (hp k) (hpt k) (Q_nonneg x y hx hy) (Q_total x y) (hSup k)
  have C := KL_supported_nonneg (p k) (Q x y) (hp k) (hpt k) (Q_nonneg x y hx hy) (Q_total x y) (hSup k)
  linarith only [A,B,C]
theorem sharp2_quadratic (x y : ℝ) (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) :
    2*endpointFeature x*endpointFeature y≤Jsharp2 x y := by
  have H0 : endpointFeature 0=0 := by norm_num [endpointFeature,FranklV22ShiftEntropyConcave.h]
  have H1 : endpointFeature 1=0 := by norm_num [endpointFeature]
  have H := sharp2_nonneg x y hx hy
  by_cases X0 : x=0
  · simpa [X0,H0] using H
  by_cases Y0 : y=0
  · simpa [Y0,H0] using H
  by_cases X1 : x=1
  · simpa [X1,H1] using H
  by_cases Y1 : y=1
  · simpa [Y1,H1] using H
  exact (quadratic_support_pointwise x y hx hy).trans
    (sharp2_dominates_literal_BB x y ⟨lt_of_le_of_ne hx.1 (Ne.symm X0),lt_of_le_of_ne hx.2 X1⟩
      ⟨lt_of_le_of_ne hy.1 (Ne.symm Y0),lt_of_le_of_ne hy.2 Y1⟩)

theorem actual_sharp_receiver {I : Type*} [Fintype I] (w x : I→ℝ)
    (hw : ∀ i,0≤w i) (hx : ∀ i,x i∈Icc (0:ℝ) 1) :
    2*(∑ i,w i*endpointFeature (x i))^2 ≤ ∑ i,∑ k,w i*w k*Jsharp2 (x i) (x k) := by
  calc
    _ = ∑ i,∑ k,w i*w k*(2*endpointFeature (x i)*endpointFeature (x k)) := by
      rw [pow_two,mul_sum,mul_sum]
      apply sum_congr rfl
      intro i _
      rw [←mul_assoc,mul_sum,sum_mul]
      apply sum_congr rfl
      intro k _
      ring
    _ ≤ _ := sum_le_sum fun i _ => sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (sharp2_quadratic _ _ (hx i) (hx k)) (mul_nonneg (hw i) (hw k))
#print axioms actual_sharp_receiver

end FranklV22YZEndpointSharpActual
