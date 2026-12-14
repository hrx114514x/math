import Suite.FranklV22YZExteriorHeldOrientationActualLaw
import Suite.FranklV22YZExteriorHeldOrientationKLReindex

namespace FranklV22YZExteriorHeldReference
open Finset Real FranklV22YZLateS30LiteralPrefix FranklV22YZEndpointGibbs
open FranklV22YZExteriorReturnedPoolProjection FranklV22YZExteriorActualMarkedReceiptTower
open FranklV22YZExteriorLiteralConditionalCategory FranklV22YZExteriorHistoricalSeed
open scoped BigOperators
open Classical
variable {A : Type*} [Fintype A]

theorem actual_held_high_unrestricted_push {M N j : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool)
    (v : Fin M→Fin 3) (df : (A×A)×(Fin j→A×A))
    (V : 0<commonMass (retainedSourceAndReturns p d H X j) (actualSourceHighCount H ∘ Prod.fst) v) :
    push (fun (z : Fin j→HeldHighPair v) i=>(z i).val) (actualHeldHighLaw p d H X v df)=
      categoryLaw (retainedSourceAndReturns p d H X j) (actualSourceHighCount H ∘ Prod.fst) df
        (actualHighPairs H) v := by
  unfold actualHeldHighLaw
  rw [FranklV22YZExteriorS4ConditionalInfo.push_category_law]
  let w := retainedSourceAndReturns p d H X j
  let o := actualSourceHighCount H ∘ (Prod.fst : (A×A)×(Fin j→A×A)→A×A)
  let q := commonLaw w o df v
  have P := retained_original_and_returns_normalized p p0 p1 d H X j
  have F0 := (common_law_exact_factor w o df P.1 P.2).2.2.1 v
  funext u
  unfold categoryLaw oneReturnEvent
  apply sum_congr rfl
  intro z _
  rcases eq_or_lt_of_le (F0 z) with Z|Z
  · have Z0 : commonLaw w o df v z=0 := Z.symm
    simp [show commonLaw (retainedSourceAndReturns p d H X j) (actualSourceHighCount H ∘ Prod.fst) df v z=0 from Z0]
  · obtain ⟨O,W⟩ := (positive_common_support w P.1 P.2 o df V z).mp Z
    have A : ∀ b,pairCountWord (actualHighPairs H z b)=v := fun b=>
      (actual_positive_retained_redraws_held p p0 p1 d H X z W b).trans O
    have E : ((fun (x : Fin j→HeldHighPair v) i=>(x i).val) ∘ projectActualHeldHigh H v) z=
        actualHighPairs H z := by
      funext i
      simp only [Function.comp_apply,projectActualHeldHigh,dif_pos A]
    by_cases Z : actualHighPairs H z=u
    · have EZ := E.trans Z
      simp only [EZ,Z,if_true]
    · have EZ : ((fun (x : Fin j→HeldHighPair v) i=>(x i).val) ∘ projectActualHeldHigh H v) z≠u :=
        fun U=>Z (E.symm.trans U)
      simp only [EZ,Z,if_false]

theorem actual_held_tuple_extension {B C : Type*} [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] (k : B→C) (v : C)
    [Fintype {z : B // k z=v}] (q : B→ℝ) (Q : ∀ z,k z≠v→q z=0) (j : ℕ)
    [DecidableEq (Fin j→B)] [Fintype (Fin j→{z : B // k z=v})] :
    push (fun (z : Fin j→{z : B // k z=v}) i=>(z i).val) (fun z=>∏ i,q (z i).val)=
      fun z=>∏ i,q (z i) := by
  let e : (Fin j→{z : B // k z=v})→(Fin j→B) := fun z i=>(z i).val
  have I : Function.Injective e := fun z y E=>funext fun i=>Subtype.ext (congrFun E i)
  change push e _ = _
  funext z
  unfold push
  rw [sum_filter]
  change (∑ y : Fin j→{z : B // k z=v}, if e y=z then (∏ i,q (y i).val) else 0) =
    ∏ i,q (z i)
  by_cases C : ∀ i,k (z i)=v
  · let h : Fin j→{z : B // k z=v} := fun i=>⟨z i,C i⟩
    have E : e h=z := rfl
    rw [sum_eq_single h]
    · rw [if_pos E]
    · intro b _ B
      exact if_neg (fun Y=>B (I (Y.trans E.symm)))
    · intro H
      exact False.elim (H (mem_univ h))
  · obtain ⟨i,Ix⟩ := not_forall.mp C
    rw [prod_eq_zero (mem_univ i) (Q (z i) Ix)]
    apply sum_eq_zero
    intro y _
    apply if_neg
    intro E
    apply Ix
    rw [←E]
    exact (y i).property

theorem held_reference_common_supported {M : ℕ}
    (param : Fin M→ℝ) (P : ∀ i,param i∈Set.Ioo (0:ℝ) 1)
    (v : Fin M→Fin 3) (d t : Fin M→Bool×Bool) (E : pairCountWord t≠v) :
    commonLaw (highPairProductReference param) pairCountWord d v t=0 := by
  let ref := highPairProductReference param
  have R := high_pair_product_reference_probability param P
  let a := heldDecode v (fun _=>false)
  have AM : 0<commonMass ref pairCountWord (pairCountWord a) :=
    common_receipt_mass_positive_of_witness ref (fun u=>(R.1 u).le) pairCountWord a (R.1 a)
  have VM : 0<commonMass ref pairCountWord v := (heldDecode_count v (fun _=>false)) ▸ AM
  change commonLaw ref pairCountWord d v t=0
  unfold commonLaw
  rw [if_neg VM.ne']
  simp only [commonJoint,if_neg E,zero_div]

theorem frozen_held_reference_unrestricted_push {M j : ℕ}
    (param : Fin M→ℝ) (P : ∀ i,param i∈Set.Ioo (0:ℝ) 1)
    (v : Fin M→Fin 3) (d : Fin M→Bool×Bool) :
    push (fun (z : Fin j→HeldHighPair v) i=>(z i).val) (heldReturnReference j param v d)=
      fun z=>∏ i,commonLaw (highPairProductReference param) pairCountWord d v (z i) := by
  let q := commonLaw (highPairProductReference param) pairCountWord d v
  unfold heldReturnReference
  have D : (fun a b : Fin M=>Classical.propDecidable (a=b)) = instDecidableEqFin M := Subsingleton.elim _ _
  let qD (D : DecidableEq (Fin M)) : (Fin M→FranklV22YZEndpointSharpActual.AB)→ℝ :=
    @commonLaw _ _ (@Pi.instFintype (Fin M) (fun _ => FranklV22YZEndpointSharpActual.AB) D inferInstance (fun _=>inferInstance))
      (highPairProductReference param) pairCountWord d v
  have QD := congrArg qD D
  have E (z : Fin j→HeldHighPair v) :
      (∏ i,qD (fun a b : Fin M=>Classical.propDecidable (a=b)) (z i).val)
      = ∏ i,qD (instDecidableEqFin M) (z i).val :=
    congrArg (fun q=>∏ i,q (z i).val) QD
  have Z : (fun (z : Fin j→HeldHighPair v)=>∏ i,qD (fun a b : Fin M=>Classical.propDecidable (a=b)) (z i).val)
      = (fun z=>∏ i,q (z i).val) := funext E
  have T := @actual_held_tuple_extension (Fin M→FranklV22YZEndpointSharpActual.AB) (Fin M→Fin 3)
    inferInstance inferInstance inferInstance inferInstance pairCountWord v
    (inferInstance : Fintype (HeldHighPair v)) q (held_reference_common_supported param P v d) j
    inferInstance inferInstance
  let e : (Fin j→HeldHighPair v)→(Fin j→Fin M→FranklV22YZEndpointSharpActual.AB) := fun z i=>(z i).val
  exact (congrArg (push e) Z).trans T

theorem actual_held_high_KL_unrestricted {M N j : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool)
    (v : Fin M→Fin 3) (df : (A×A)×(Fin j→A×A))
    (V : 0<commonMass (retainedSourceAndReturns p d H X j) (actualSourceHighCount H ∘ Prod.fst) v)
    (param : Fin M→ℝ) (P : ∀ i,param i∈Set.Ioo (0:ℝ) 1) (dRef : Fin M→Bool×Bool) :
    KL (actualHeldHighLaw p d H X v df) (heldReturnReference j param v dRef) =
      KL (categoryLaw (retainedSourceAndReturns p d H X j) (actualSourceHighCount H ∘ Prod.fst) df (actualHighPairs H) v)
        (fun z=>∏ i,commonLaw (highPairProductReference param) pairCountWord dRef v (z i)) := by
  let e : (Fin j→HeldHighPair v)→(Fin j→Fin M→Bool×Bool) := fun z i=>(z i).val
  have I : Function.Injective e := fun z y E=>funext fun i=>Subtype.ext (congrFun E i)
  rw [←actual_held_high_unrestricted_push p p0 p1 d H X v df V,
    ←frozen_held_reference_unrestricted_push param P v dRef]
  exact (held_kl_injective_push e I _ _).symm

end FranklV22YZExteriorHeldReference
#print axioms FranklV22YZExteriorHeldReference.actual_held_high_KL_unrestricted

