import Suite.FranklV22ThreeCopyMaskFlag

namespace FranklV22ThreeCopyFairReturns
open Finset 
noncomputable section
variable {A R : Type*} [Fintype A] [DecidableEq R]

def first_active (on : A→Bool) (z : A×A) : Prop := on z.1=true ∧ on z.2=false
def second_active (on : A→Bool) (z : A×A) : Prop := on z.1=false ∧ on z.2=true

instance (on : A→Bool) (z : A×A) : Decidable (first_active on z) := by unfold first_active; infer_instance
instance (on : A→Bool) (z : A×A) : Decidable (second_active on z) := by unfold second_active; infer_instance

/-- Exact exchange-symmetric fair orientation at a fixed one-active
receipt, with the actual finite conditional masses. -/
theorem fair_orientation (p : A×A→ℝ) (rec : A×A→R) (on : A→Bool) (r : R)
    (hsym : ∀ z,p z.swap=p z) (hrec : ∀ z,rec z.swap=rec z) :
    let a := ∑ z : A×A,if rec z=r ∧ first_active on z then p z else 0
    let b := ∑ z : A×A,if rec z=r ∧ second_active on z then p z else 0
    a=b := by
  dsimp only
  apply Fintype.sum_equiv (Equiv.prodComm A A)
  intro z
  change _ = (if rec z.swap=r ∧ second_active on z.swap then p z.swap else 0)
  rw [hrec,hsym]
  unfold first_active second_active
  simp [and_comm]

/-- Conditional on one-active, the OR of the first arms of j independent
returned pairs misses the unique active word with the exact probability 2⁻ʲ. -/
theorem one_active_pool_miss (j : ℕ) :
    (∑ z : Fin j→Bool, if ∀ i,z i=false then
      ∏ i,FranklV10MaskedThresholdProcess.bernoulliMass (1/2) (z i) else 0) =
      (1/(2:ℝ))^j := by
  rw [FranklV22ThreeCopyFlagTests.one_active_miss]
  norm_num

end
end FranklV22ThreeCopyFairReturns
#print axioms FranklV22ThreeCopyFairReturns.fair_orientation
