import Suite.PPTV24QuantSourceArraySupport
import Suite.PPTV24ActualSimultaneousSlotSelection
import Suite.PPTV15OrdinaryBobAction
namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option maxHeartbeats 1500000
variable {B P : Type} {k s : ℕ} [Fintype B] [DecidableEq B] [Fintype P]

def quantSourceNextProj (Proj : P→Fin s→Matrix B B ℂ)
    (a : QuantTestAssignment P k) (l : QuantOrderedPair k s) :
    Matrix (QuantSlot k→B) (QuantSlot k→B) ℂ :=
  let c := quantFirstChoice l
  let e := quantSecondChoice l
  let r := quantChoiceSlot c
  let t := quantChoiceSlot e
  tensorProductMatrix (Function.update
    (Function.update (fun _ : QuantSlot k => (1 : Matrix B B ℂ)) r (Proj (a r) c.2.2))
      t (Proj (a t) e.2.2))

theorem quant_source_next_projection_action (Proj : P→Fin s→Matrix B B ℂ)
    (a : QuantTestAssignment P k) (l : QuantOrderedPair k s) (y : Tensor (QuantSlot k) B) :
    let c := quantFirstChoice l
    let e := quantSecondChoice l
    let r := quantChoiceSlot c
    let t := quantChoiceSlot e
    quantSourceNextProj Proj a l*ᵥy =
      slotAct t (Proj (a t) e.2.2) (slotAct r (Proj (a r) c.2.2) y) := by
  dsimp only
  let c := quantFirstChoice l
  let e := quantSecondChoice l
  let r := quantChoiceSlot c
  let t := quantChoiceSlot e
  have rt : r≠t := fun h=>quant_choices_distinct_groups l (congrArg (fun j : QuantSlot k=>j.1) h)
  rw [slotAct_as_tensor_mulVec,slotAct_as_tensor_mulVec,Matrix.mulVec_mulVec,tensorProductMatrix_mul]
  apply congrArg (fun Q : QuantSlot k→Matrix B B ℂ=>tensorProductMatrix Q*ᵥy)
  funext j
  change Function.update (Function.update (fun _ : QuantSlot k => (1:Matrix B B ℂ)) r (Proj (a r) c.2.2))
      t (Proj (a t) e.2.2) j =
    Function.update (fun _ : QuantSlot k=>(1:Matrix B B ℂ)) t (Proj (a t) e.2.2) j *
      Function.update (fun _ : QuantSlot k=>(1:Matrix B B ℂ)) r (Proj (a r) c.2.2) j
  by_cases jr : j=r
  · subst j; simp [Function.update_of_ne rt]
  · by_cases jt : j=t
    · subst j; simp [Function.update_of_ne rt.symm]
    · simp [Function.update_of_ne jr,Function.update_of_ne jt]

def quantOrderedPairEquivFin (k s : ℕ) :
    QuantOrderedPair k s≃Fin (12*k^2*s^2) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin]; exact quant_ordered_pair_card k s)

def quantSourceNextTests (Proj : P→Fin s→Matrix B B ℂ)
    (a : QuantTestAssignment P k) (l : Fin (12*k^2*s^2)) :
    Matrix (QuantSlot k→B) (QuantSlot k→B) ℂ :=
  quantSourceNextProj Proj a ((quantOrderedPairEquivFin k s).symm l)

theorem quant_source_next_test_multiplicity (q q' : ℕ) (Proj : P→Fin s→Matrix B B ℂ)
    (h : QuantitativeMultiplicity q s Proj) (qmul : (1+4*k*s)*q'≤q) :
    QuantitativeMultiplicity q' (12*k^2*s^2) (quantSourceNextTests (k:=k) Proj) := by
  intro W _ wh y hY
  have ub : (1+Fintype.card (QuantSlot k)*s)*Fintype.card W≤q := by
    simp only [QuantSlot,QuantGroup,Fintype.card_prod,Fintype.card_fin]
    exact (Nat.mul_le_mul_left _ wh).trans qmul
  obtain ⟨a,ha⟩ := actual_constant_slot_selection (R:=QuantSlot k) (B:=B) (P:=P) (W:=W) s q Proj h ub y hY
  refine ⟨a,?_⟩
  intro w l
  let p := (quantOrderedPairEquivFin k s).symm l
  have rt : quantChoiceSlot (quantFirstChoice p)≠quantChoiceSlot (quantSecondChoice p) :=
    fun he => quant_choices_distinct_groups p (congrArg (fun t : QuantSlot k=>t.1) he)
  change quantSourceNextProj Proj a p *ᵥ y w≠0
  rw [quant_source_next_projection_action]
  exact ha w _ _ rt _ _

#print axioms quant_source_next_projection_action
#print axioms quant_source_next_test_multiplicity
end
end LeanSuite.PPTSlot

