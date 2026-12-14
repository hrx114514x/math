import Suite.FranklV22YZExteriorHeldOrientationReference

namespace FranklV22YZExteriorHeldReference
open Finset FranklV22YZLateS30LiteralPrefix FranklV22YZEndpointSharpActual
open scoped BigOperators
open Classical
variable {I : Type*} [Fintype I]

def heldReturnIndexEquiv (j : ℕ) (v : I→Fin 3) :
    (Fin j→HeldHighPair v) ≃ (FreeSite v→(Fin j→Bool)) :=
  (Equiv.piCongrRight (fun _=>heldPairEquiv v)).trans (Equiv.piComm (fun (_ : Fin j) (_ : FreeSite v)=>Bool))

noncomputable def heldReturnReference (j : ℕ) (p : I→ℝ) (v : I→Fin 3)
    (d : I→AB) (z : Fin j→HeldHighPair v) : ℝ :=
  ∏ b,commonLaw (highPairProductReference p) pairCountWord d v (z b).val

theorem actual_frozen_product_uniform_indices (j : ℕ) (p : I→ℝ) (P : ∀ i,p i∈Set.Ioo (0:ℝ) 1)
    (v : I→Fin 3) (d : I→AB) (index : FreeSite v→(Fin j→Bool)) :
    heldReturnReference j p v d ((heldReturnIndexEquiv j v).symm index)=
      ∏ _ : FreeSite v,(1/(2:ℝ)^j) := by
  unfold heldReturnReference
  simp_rw [actual_high_reference_held_uniform p P v d]
  simp only [prod_const,card_univ,Fintype.card_fin,Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  rw [div_pow,div_pow,one_pow,one_pow,←pow_mul,←pow_mul]
  rw [mul_comm (Fintype.card (FreeSite v)) j]

def heldPoolPresent {j : ℕ} {v : I→Fin 3}
    (z : Fin j→HeldHighPair v) (σ : Fin j→Bool) (i : I) : Bool :=
  decide (∃ b, (if σ b then ((z b).val i).2 else ((z b).val i).1)=true)

theorem actual_frozen_orientation_unique_omission {j : ℕ} {v : I→Fin 3}
    (z : Fin j→HeldHighPair v) (σ : Fin j→Bool) (i : FreeSite v) :
    heldPoolPresent z σ i.val=false ↔ heldReturnIndexEquiv j v z i=σ := by
  have T (b : Fin j) : ((z b).val i.val).2 = !((z b).val i.val).1 := by
    have C := congrFun (z b).property i.val
    change countBit ((z b).val i.val).1 ((z b).val i.val).2=v i.val at C
    rw [i.property] at C
    cases F : ((z b).val i.val).1 <;> cases S : ((z b).val i.val).2 <;> simp_all [countBit]
  unfold heldPoolPresent
  simp only [decide_eq_false_iff_not,not_exists]
  rw [funext_iff]
  apply forall_congr'
  intro b
  change (¬(if σ b then ((z b).val i.val).2 else ((z b).val i.val).1)=true) ↔ ((z b).val i.val).1=σ b
  rw [T]
  cases σ b <;> cases ((z b).val i.val).1 <;> decide

theorem actual_frozen_two_three_index_sizes :
    Fintype.card (Fin 2→Bool)=4 ∧ Fintype.card (Fin 3→Bool)=8 := by
  simp [Fintype.card_fun]

end FranklV22YZExteriorHeldReference
#print axioms FranklV22YZExteriorHeldReference.actual_frozen_product_uniform_indices
#print axioms FranklV22YZExteriorHeldReference.actual_frozen_orientation_unique_omission
