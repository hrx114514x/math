import Suite.FranklV22YZExteriorB4ExactPhysicalPayment

namespace FranklV22YZExteriorOriginalFourClasses
open Real Set Finset FranklV22YZLateS30LiteralPrefix
open FranklV22YZExteriorActualPhysicalOverflowBudget
open FranklV22YZExteriorPrices FranklV22YZActualSecondPlane
open scoped BigOperators
open Classical
variable {A P C : Type*} [Fintype A] [Fintype P] [Fintype C] [DecidableEq C]

inductive PhysicalReadPhase
 | first | second | extra
 deriving DecidableEq

def deletionPhaseCondition (q : PhysicalReadPhase) (Z : Site P C) : Prop :=
  match q with
  | .first => ent Z≤0.09
  | .second => ent Z∈Icc (0.09:ℝ) 0.295
  | .extra => 0.295≤ent Z ∧ 0.158*avg Z≤feat Z

noncomputable def physicalB4Tier (q : PhysicalReadPhase) (Z : Site P C) : Tier :=
  match q with
  | .first => .first
  | .second => if avg Z<0.61230 then .ordinaryLow else .ordinaryHigh
  | .extra => if avg Z<0.61230 then .featureLow else .featureHigh

theorem physical_B4_original_tier_from_phase
    (q : PhysicalReadPhase) (Z : Site P C) (E : deletionPhaseCondition q Z) :
    category (physicalB4Tier q Z) Z := by
  cases q with
  | first => exact E
  | second =>
    by_cases L : avg Z<0.61230
    · simpa [physicalB4Tier,L,category] using ⟨L.le,E⟩
    · simpa [physicalB4Tier,L,category] using ⟨le_of_not_gt L,E⟩
  | extra =>
    by_cases L : avg Z<0.61230
    · simpa [physicalB4Tier,L,category] using ⟨L.le,E⟩
    · simpa [physicalB4Tier,L,category] using ⟨le_of_not_gt L,E⟩

/-- At the literal source boundary the fit joins the high category exactly,
and so selects no mark. The low mark is independent of T. -/
theorem physical_B4_mark_assignment
    (q : PhysicalReadPhase) (Z : Site P C) :
    exactB4MarkTier (physicalB4Tier q Z) =
      if avg Z<0.61230 then
        match q with
        | .first => .unmarked
        | .second => .secondLow
        | .extra => .featureLow
      else .unmarked := by
  cases q <;> by_cases H : avg Z<0.61230 <;> simp [physicalB4Tier,exactB4MarkTier,H]

end FranklV22YZExteriorOriginalFourClasses
#print axioms FranklV22YZExteriorOriginalFourClasses.physical_B4_original_tier_from_phase
