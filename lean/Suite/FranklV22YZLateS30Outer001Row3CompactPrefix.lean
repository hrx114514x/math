import Suite.FranklV22YZLateS30CancelledPairCover

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace FranklV22YZLateS30Outer001Row3CompactPrefix
open FranklV22YZLateS30Outer001TileParameters
open FranklV22YZLateS30CancelledPairCover (check)

def tilePass (i : ℕ) : Bool :=
  let Q := tileAt row3 i
  match build Q row3.forced row3.factor row3.fee with
  | some r => check r Q 0.001 15
  | none => false

theorem original_row3_prefix_compact_checks : (List.range 20).all tilePass=true := by
  native_decide
#print axioms original_row3_prefix_compact_checks
end FranklV22YZLateS30Outer001Row3CompactPrefix
