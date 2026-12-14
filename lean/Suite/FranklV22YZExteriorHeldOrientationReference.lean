import Suite.FranklV22YZExteriorHistoricalPhysicalSeedChain
import Suite.FranklV22YZEndpointSharpActual

namespace FranklV22YZExteriorHeldReference
open Finset Set FranklV22YZLateS30LiteralPrefix FranklV22YZEndpointSharpActual
open FranklV22YZExteriorLiteralConditionalCategory
open scoped BigOperators
open Classical
variable {I : Type*} [Fintype I]

abbrev FreeSite (v : I→Fin 3) := {i : I // v i=1}
def pairCountWord (z : I→AB) (i : I) : Fin 3 := countBit (z i).1 (z i).2
abbrev HeldHighPair (v : I→Fin 3) := {z : I→AB // pairCountWord z=v}

def heldDecode (v : I→Fin 3) (w : FreeSite v→Bool) (i : I) : AB :=
  if B : v i=1 then (w ⟨i,B⟩,!w ⟨i,B⟩)
  else if v i=0 then (false,false) else (true,true)

theorem heldDecode_count (v : I→Fin 3) (w : FreeSite v→Bool) : pairCountWord (heldDecode v w)=v := by
  funext i
  unfold pairCountWord heldDecode
  by_cases E : v i=1
  · rw [dif_pos E,E]
    cases w ⟨i,E⟩ <;> simp [countBit]
  · rw [dif_neg E]
    by_cases F : v i=0
    · simp [F,countBit]
    · have T (c : Fin 3) : c=0∨c=1∨c=2 := by fin_cases c <;> decide
      have G : v i=2 := by simpa [F,E] using T (v i)
      simp [F,G,countBit]

def heldPairEquiv (v : I→Fin 3) : HeldHighPair v ≃ (FreeSite v→Bool) where
  toFun z i := (z.val i).1
  invFun w := ⟨heldDecode v w,heldDecode_count v w⟩
  right_inv w := by
    funext i
    simp [heldDecode,i.property]
  left_inv z := by
    apply Subtype.ext
    funext i
    have Z := congrFun z.property i
    change countBit (z.val i).1 (z.val i).2=v i at Z
    cases A : (z.val i).1 <;> cases B : (z.val i).2 <;>
      simp [A,B,countBit] at Z <;> simp [heldDecode,A,B,←Z,Prod.ext_iff]

noncomputable def highPairProductReference (p : I→ℝ) (z : I→AB) : ℝ :=
  ∏ i,Q (1-p i) (1-p i) (z i)

theorem high_pair_product_reference_probability (p : I→ℝ) (P : ∀ i,p i∈Ioo (0:ℝ) 1) :
    (∀ z,0<highPairProductReference p z) ∧ ∑ z,highPairProductReference p z=1 := by
  constructor
  · intro z
    apply prod_pos
    intro i _
    have R : 1-p i ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr (P i).2,sub_lt_self _ (P i).1⟩
    exact Q_positive _ _ R R _
  · unfold highPairProductReference
    rw [←Fintype.prod_sum (fun i=>Q (1-p i) (1-p i))]
    simp [Q_total]

theorem high_pair_product_reference_constant_in_count (p : I→ℝ) (v : I→Fin 3)
    (z z' : HeldHighPair v) :
    highPairProductReference p z.val=highPairProductReference p z'.val := by
  unfold highPairProductReference
  apply prod_congr rfl
  intro i _
  have G : countBit (z.val i).1 (z.val i).2=countBit (z'.val i).1 (z'.val i).2 :=
    (congrFun z.property i).trans (congrFun z'.property i).symm
  cases za : (z.val i).1 <;> cases zb : (z.val i).2 <;>
  cases zc : (z'.val i).1 <;> cases zd : (z'.val i).2 <;>
    simp_all [countBit, Q, FranklV22YZEndpointBB.q, FranklV22YZEndpointBB.om, mul_comm]

/-- The literal product Bernoulli high pair reference, conditioned on its
complete multiplicity word, is uniform on the held orientation fibre. -/
theorem actual_high_reference_held_uniform (p : I→ℝ) (P : ∀ i,p i∈Ioo (0:ℝ) 1)
    (v : I→Fin 3) (d : I→AB) (z : HeldHighPair v) :
    commonLaw (highPairProductReference p) pairCountWord d v z.val=
      1/(Fintype.card (FreeSite v→Bool):ℝ) := by
  let a := highPairProductReference p z.val
  have AN : 0<a := (high_pair_product_reference_probability p P).1 z.val
  have R : commonMass (highPairProductReference p) pairCountWord v =
      (Fintype.card (FreeSite v→Bool):ℝ)*a := by
    classical
    unfold commonMass commonJoint
    have Fil : (∑ y : I→AB,if pairCountWord y=v then highPairProductReference p y else 0) =
        ∑ y∈univ.filter (fun y : I→AB=>pairCountWord y=v),highPairProductReference p y := by
      rw [sum_filter]
    calc
      _ = ∑ y∈univ.filter (fun y : I→AB=>pairCountWord y=v),highPairProductReference p y := by
        refine Eq.trans ?_ Fil
        apply sum_congr rfl
        intro y _
        by_cases Y : pairCountWord y=v <;> simp [Y]
      _ = ∑ y : HeldHighPair v,highPairProductReference p y.val :=
        Finset.sum_subtype (p:=fun y : I→AB=>pairCountWord y=v) _ (fun _=>by simp) _
      _ = _ := by
        have U (y : HeldHighPair v) : highPairProductReference p y.val=a :=
          high_pair_product_reference_constant_in_count p v y z
        simp_rw [U]
        simp [Fintype.card_congr (heldPairEquiv v)]
  have M : 0<commonMass (highPairProductReference p) pairCountWord v :=
    z.property ▸ common_receipt_mass_positive_of_witness _ (fun y=>(high_pair_product_reference_probability p P).1 y|>.le) _ z.val AN
  unfold commonLaw commonJoint
  rw [if_neg M.ne',if_pos z.property,R]
  change a/((Fintype.card (FreeSite v→Bool):ℝ)*a)=_
  field_simp [AN.ne'] <;> ring

end FranklV22YZExteriorHeldReference
#print axioms FranklV22YZExteriorHeldReference.actual_high_reference_held_uniform
