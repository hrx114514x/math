import Suite.FranklV22YZExteriorHeldOrientationSlotKLaw
import Suite.FranklV22YZExteriorHeldOrientationConditionalKLDifference
import Suite.FranklV22YZExteriorHeldOrientationInputKLSplit

namespace FranklV22YZExteriorHeldReference
open Finset FranklV22YZLateS30LiteralPrefix FranklV22YZEndpointGibbs
open FranklV22YZExteriorLiteralConditionalCategory FranklV22YZExteriorHistoricalSeed
open FranklV22YZExteriorReturnedPoolProjection FranklV22YZExteriorActualMarkedReceiptTower
open FranklV22YZExteriorS4JPre FranklV22YZReceiptFuture
open scoped BigOperators
open Classical
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C]

theorem positive_mass_category_after_push (p : A→ℝ) (p0 : ∀ z,0≤p z) (p1 : ∑ z,p z=1)
    (b : A→B) (f : B→C) (d : A) (v : C) (M : 0<commonMass p (f∘b) v) :
    categoryLaw p (f∘b) d b v=commonLaw (push b p) f (b d) v := by
  have Mass : commonMass p (f∘b) v=commonMass (push b p) f v := by
    rw [commonMass_eq_push,commonMass_eq_push,push_comp]
  have Mp : 0<commonMass (push b p) f v := Mass ▸ M
  funext q
  apply mul_left_cancel₀ M.ne'
  rw [category_weighted_joint_atom p p0 p1]
  conv_rhs => rw [Mass]
  rw [(common_law_exact_factor (push b p) f (b d) (push_nonneg b p p0) ((push_total b p).trans p1)).2.2.2.2.1]
  unfold commonJoint oneReturnEvent push
  by_cases Z : f q=v
  · rw [if_pos Z,sum_filter]
    apply sum_congr rfl
    intro a _
    by_cases E : b a=q <;> simp [E,Z]
  · rw [if_neg Z]
    apply sum_eq_zero
    intro a _
    by_cases E : b a=q <;> simp [E,Z]

noncomputable def originalHighPairLaw {M : ℕ} (p : A→ℝ) (H : A→Fin M→Bool) :=
  push (fun (a : A×A) i=>(H a.1 i,H a.2 i)) (fun a=>p a.1*p a.2)

set_option maxHeartbeats 240000 in
theorem actual_original_held_return_input_KL {M N j : ℕ}
    (p : A→ℝ) (p0 : ∀ a,0≤p a) (p1 : ∑ a,p a=1) (d : A×A)
    (H : A→Fin M→Bool) (X : A→Fin N→Bool) (df : (A×A)×(Fin j→A×A))
    (param : Fin M→ℝ) (P : ∀ i,param i∈Set.Ioo (0:ℝ) 1) :
    let w := retainedSourceAndReturns p d H X j
    let o := actualSourceHighCount H ∘ Prod.fst
    let b := actualHighPairs (j:=j) H
    let src := originalHighPairLaw p H
    let ref := highPairProductReference param
    let Q := fun v=>commonLaw ref pairCountWord (fun _=>(false,false)) v
    (∑ v,commonMass w o v*KL (categoryLaw w o df b v) (fun z=>∏ i,Q v (z i)))=
      conditionalTC w b o+(j:ℝ)*(KL src ref-KL (push pairCountWord src) (push pairCountWord ref)) := by
  dsimp only
  let w := retainedSourceAndReturns p d H X j
  let o := actualSourceHighCount H ∘ (Prod.fst : (A×A)×(Fin j→A×A)→A×A)
  let b := actualHighPairs (j:=j) H
  let src := originalHighPairLaw p H
  let ref := highPairProductReference param
  let Q := fun v=>commonLaw ref pairCountWord (fun _=>(false,false)) v
  let pp : A×A→ℝ := fun a=>p a.1*p a.2
  let K := actualSourceHighCount H
  let B := fun (a : A×A) i=>(H a.1 i,H a.2 i)
  have W := retained_original_and_returns_normalized p p0 p1 d H X j
  have P0 : ∀ a,0≤pp a := fun a=>mul_nonneg (p0 a.1) (p0 a.2)
  have P1 := FranklV22YZExteriorActualMarkedMoments.om_pair_law_normalized p p1
  have R := high_pair_product_reference_probability param P
  have Src0 : ∀ a,0≤src a := push_nonneg B pp P0
  have Ms (v : Fin M→Fin 3) : commonMass w o v=commonMass pp K v :=
    actual_retained_original_pair_marginal p p0 p1 d H X j (fun z=>K z=v)
  have Mass (v : Fin M→Fin 3) : commonMass pp K v = commonMass src pairCountWord v := by
    rw [commonMass_eq_push,commonMass_eq_push,show src=push B pp by rfl,push_comp]
    rfl
  have Support (v z) (A : 0<commonMass w o v) (B : 0<categoryLaw w o df b v z) :
      ∀ i,0<Q v (z i) := by
    obtain ⟨a,U,C⟩ := (categoryLaw_positive_iff w W.1 W.2 o df b v z).mp B
    obtain ⟨D,Az⟩ := (positive_common_support w W.1 W.2 o df A a).mp C
    intro i
    have Hcount : pairCountWord (z i)=v := by
      rw [←U]
      exact (actual_positive_retained_redraws_held p p0 p1 d H X a Az i).trans D
    have RefM : 0<commonMass ref pairCountWord v :=
      Hcount ▸ common_receipt_mass_positive_of_witness _ (fun a=>(R.1 a).le) _ (z i) (R.1 (z i))
    change 0<commonLaw ref pairCountWord (fun _ : Fin M=>(false,false)) v (z i)
    unfold commonLaw
    rw [if_neg RefM.ne']
    have L : commonJoint ref pairCountWord v (z i)=ref (z i) := by
      simp only [commonJoint, Hcount, if_true]
    rw [L]
    exact div_pos (R.1 (z i)) RefM
  rw [held_input_product_KL_exact w W.1 W.2 o df b Q Support]
  have JKL (i : Fin j) :
      (∑ v,commonMass w o v*KL (categoryLaw w o df (fun z=>b z i) v) (Q v))=
        KL src ref-KL (push pairCountWord src) (push pairCountWord ref) := by
    rw [←held_conditional_KL_as_difference pairCountWord src ref (fun _=>(false,false))
      Src0 (fun a=>(R.1 a).le) (fun a _=>R.1 a)]
    apply sum_congr rfl
    intro v _
    rcases eq_or_lt_of_le ((common_law_exact_factor w o df W.1 W.2).1 v) with Z|Z
    · have Z' : commonMass src pairCountWord v=0 := (Mass v).symm.trans ((Ms v).symm.trans Z.symm)
      simp only [←Z,Z',zero_mul]
    · have MM : commonMass src pairCountWord v=commonMass w o v := (Mass v).symm.trans (Ms v).symm
      rw [MM]
      have LL : categoryLaw w o df (fun z=>b z i) v = commonLaw src pairCountWord (fun _ : Fin M=>(false,false)) v := by
        trans categoryLaw pp K d B v
        · funext x
          apply mul_left_cancel₀ Z.ne'
          have L := actual_held_slot_weighted_marginal p p0 p1 d H X i v df x
          dsimp only at L
          rw [←Ms] at L
          exact L
        · have M : 0<commonMass pp (pairCountWord∘B) v := by
            change 0<commonMass pp K v
            rw [←Ms]
            exact Z
          trans commonLaw src pairCountWord (B d) v
          · exact positive_mass_category_after_push pp P0 P1 B pairCountWord d v M
          · have V : 0<commonMass src pairCountWord v := MM.symm ▸ Z
            funext x
            unfold commonLaw
            simp only [if_neg V.ne']
      rw [LL]
  simp_rw [JKL]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rfl

end FranklV22YZExteriorHeldReference
#print axioms FranklV22YZExteriorHeldReference.actual_original_held_return_input_KL
