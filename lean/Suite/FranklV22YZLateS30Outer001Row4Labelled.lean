import Suite.FranklV22YZLateS30Outer001Row4
import Suite.FranklV22YZLateS30Outer001RowAssembly
import Suite.FranklV22YZLateS30Outer001FourthRowLastLabelled

namespace FranklV22YZLateS30Outer001Row4Labelled
open Set Finset FranklV22YZIntervals
open scoped BigOperators
open FranklV22YZLateS30Outer001TileParameters
open FranklV22YZLateS30Outer001Row4 (original_row4_certificate)
open FranklV22YZLateS30Outer001RowAssembly (original_001_row_from_directed_tiles)
open FranklV22YZLateS30ActualLabelledOuter (labelledLower)
open FranklV22YZLateS30Outer001FourthRowLastLabelled (accountingRow)
open FranklV22YZLateOuterNumerator (roof)
open FranklV22YZEarlyRawTransfer (sourceT)
open FranklV22YZEarlyTangent (A0)
open FranklV10MaskedConstants (bitEntropy)

/-- The fourth .001 row of the actual B.5/S30 outer calculation, from
the 24 whole rational q cells to the original finite labelled histories
and the explicit original lower-account hypothesis. -/
theorem original_row4_all_labelled_histories {C I : Type*} [Fintype C] [Fintype I]
    (v : C→ℝ) (w z : C→I→ℝ) (m q score : ℝ)
    (hv0 : ∀ j,0≤v j) (hv : ∑ j,v j=1)
    (hw0 : ∀ j i,0≤w j i) (hw : ∀ j,∑ i,w j i=1)
    (hz : ∀ j i,z j i∈Icc (0:ℝ) 1)
    (hm : ∑ j,v j*(∑ i,w j i*z j i)=m)
    (he : ∑ j,v j*(∑ i,w j i*bitEntropy (z j i))=m*A0 q)
    (qBand : q∈Icc (0.902:ℝ) 0.91324)
    (meanFloor : 0.64≤m) (entropyFloor : (0.295:ℝ)≤m*A0 q)
    (account : labelledLower accountingRow v w z m≤score/sourceT) :
    0<score := by
  apply original_001_row_from_directed_tiles row4 (by norm_num [row4])
    (by norm_num [row4]) (by norm_num [row4]) (by norm_num [row4,roof])
    original_row4_certificate v w z m q score hv0 hv hw0 hw hz hm he
    (by simpa only [row4,Rat.cast_ofScientific] using qBand)
    (by linarith only [meanFloor])
    (by simpa only [row4,Rat.cast_ofScientific] using meanFloor) entropyFloor
  intro r i Hr
  have Ea := (build_fixes_allowance_and_floor Hr).1
  simpa only [labelledLower,Ea,accountingRow] using account

end FranklV22YZLateS30Outer001Row4Labelled
#print axioms FranklV22YZLateS30Outer001Row4Labelled.original_row4_all_labelled_histories
