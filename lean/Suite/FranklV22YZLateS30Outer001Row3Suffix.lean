import Suite.FranklV22YZLateS30Outer001DirectedAffine

set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace FranklV22YZLateS30Outer001Row3Suffix
open Real Set Finset FranklV22YZIntervals
open scoped BigOperators
open FranklV22YZLateS30Outer001TileParameters
open FranklV22YZLateS30Outer001DirectedAffine (check actual_normalized_formula_from_tile_check)
open FranklV22YZLateOuterRowCoefficients (Row)
open FranklV22YZLateOuterMeanTransport (normalizedFormula)
open FranklV22YZLateFirstOuterConfig (trueK trueDelta)
open FranklV22YZEarlyTangent (A0)

def tileCheck (D : Design) (i : ℕ) (slope intercept target : ℚ) (depth : ℕ) : Bool :=
  let Q := tileAt D i
  match build Q D.forced D.factor D.fee with
  | some r => check r Q slope intercept target depth
  | none => false

def coefficients : ℕ → ℚ × ℚ
  | 20 => (0.218, -0.1196)
  | 21 => (0.228, -0.1189)
  | 22 => (0.238, -0.1182)
  | 23 => (0.258, -0.1174)
  | 24 => (0.268, -0.1167)
  | 25 => (0.278, -0.1161)
  | 26 => (0.298, -0.1154)
  | 27 => (0.308, -0.1148)
  | 28 => (0.328, -0.1141)
  | 29 => (0.338, -0.1135)
  | 30 => (0.348, -0.1130)
  | 31 => (0.368, -0.1124)
  | 32 => (0.378, -0.1119)
  | 33 => (0.388, -0.1113)
  | _ => (0,0)
def suffixCheck : Bool :=
  (List.range 14).all (fun j=>let i:=20+j; let (s,b):=coefficients i; tileCheck row3 i s b 0.001 15)
theorem original_row3_suffix_affine_checks : suffixCheck=true := by native_decide
#print axioms original_row3_suffix_affine_checks
end FranklV22YZLateS30Outer001Row3Suffix
