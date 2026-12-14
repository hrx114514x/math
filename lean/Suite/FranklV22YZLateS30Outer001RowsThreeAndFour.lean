import Suite.FranklV22YZLateS30Outer001Row3OriginalLabelled
import Suite.FranklV22YZLateS30Outer001Row4Labelled

namespace FranklV22YZLateS30Outer001RowsThreeAndFour
open Set Finset FranklV22YZIntervals
open scoped BigOperators
open FranklV22YZLateS30Outer001FourthRowLastLabelled (accountingRow)
open FranklV22YZLateS30ActualLabelledOuter (labelledLower)
open FranklV22YZLateS30Outer001Row3OriginalLabelled (original_row3_all_labelled_histories)
open FranklV22YZLateS30Outer001Row4Labelled (original_row4_all_labelled_histories)
open FranklV22YZEarlyRawTransfer (sourceT)
open FranklV22YZEarlyTangent (A0)
open FranklV10MaskedConstants (bitEntropy)

theorem original_labelled_064_complete_band
    {C I : Type*} [Fintype C] [Fintype I]
    (v : C→ℝ) (w z : C→I→ℝ) (m q score : ℝ)
    (hv0 : ∀ j,0≤v j) (hv : ∑ j,v j=1)
    (hw0 : ∀ j i,0≤w j i) (hw : ∀ j,∑ i,w j i=1)
    (hz : ∀ j i,z j i∈Icc (0:ℝ) 1)
    (hm : ∑ j,v j*(∑ i,w j i*z j i)=m)
    (he : ∑ j,v j*(∑ i,w j i*bitEntropy (z j i))=m*A0 q)
    (qBand : q∈Icc (0.850:ℝ) 0.91324)
    (mFloor : 0.64≤m) (eFloor : (0.295:ℝ)≤m*A0 q)
    (account : labelledLower accountingRow v w z m≤score/sourceT) :
    0<score := by
  rcases le_total q (0.902:ℝ) with L|R
  · exact original_row3_all_labelled_histories v w z m q score
      hv0 hv hw0 hw hz hm he ⟨qBand.1,L⟩ mFloor eFloor account
  · exact original_row4_all_labelled_histories v w z m q score
      hv0 hv hw0 hw hz hm he ⟨R,qBand.2⟩ mFloor eFloor account
end FranklV22YZLateS30Outer001RowsThreeAndFour
#print axioms FranklV22YZLateS30Outer001RowsThreeAndFour.original_labelled_064_complete_band
