import Suite.FranklV22YZLateS30Outer001DirectedAffine

namespace FranklV22YZLateS30Outer001FourthRowLastTile
open Real Set Finset FranklV22YZIntervals
open scoped BigOperators
open FranklV22YZLateS30Outer001TileParameters
open FranklV22YZLateS30Outer001DirectedAffine (check actual_normalized_formula_from_tile_check)
open FranklV22YZLateOuterRowCoefficients (Row)
open FranklV22YZLateOuterMeanTransport (normalizedFormula)
open FranklV22YZLateFirstOuterConfig (trueK trueDelta)
open FranklV22YZEarlyTangent (A0)

def Q : QInterval := tileAt row4 23
def trial : Option Row := build Q row4.forced row4.factor row4.fee
def fullCheck : Bool := match trial with
  | some r=>check r Q 0.5 (-0.11) 0.05 12
  | none=>false

theorem actual_fourth_row_last_tile_numeric : fullCheck=true := by native_decide
#print axioms actual_fourth_row_last_tile_numeric

/-- Includes the literal finite original normalized inequality, not just a checker return. -/
theorem actual_fourth_row_last_tile_finite {I : Type*} [Fintype I]
    (p x : I→ℝ) (q : ℝ) {r : Row} (Hr : trial=some r)
    (HQ : Holds Q q) (P : ∀ i,0≤p i) (S : ∑ i,p i=1) (X : ∀ i,x i∈Set.Ioc (0:ℝ) 1)
    (Fit : ∑ i,p i*A0 (x i)=A0 q) (Cap : (r.m:ℝ)*(∑ i,p i*(x i)⁻¹)≤1) :
    (0.05:ℝ)<normalizedFormula p x q trueK (r.tau:ℝ) trueDelta r.allowance (r.m:ℝ) := by
  have H := actual_fourth_row_last_tile_numeric
  unfold fullCheck at H
  rw [Hr] at H
  simpa only [Rat.cast_ofScientific] using actual_normalized_formula_from_tile_check r p x q
    0.5 (-0.11) 0.05 12 HQ P S X Fit Cap H

theorem actual_fourth_row_last_tile_has_constructed_row : ∃ r,trial=some r := by
  have H := actual_fourth_row_last_tile_numeric
  unfold fullCheck at H
  cases Ht : trial with
  | none => simp [Ht] at H
  | some r => exact ⟨r,rfl⟩

end FranklV22YZLateS30Outer001FourthRowLastTile
#print axioms FranklV22YZLateS30Outer001FourthRowLastTile.actual_fourth_row_last_tile_finite
#print axioms FranklV22YZLateS30Outer001FourthRowLastTile.actual_fourth_row_last_tile_has_constructed_row
