import Suite.FranklV22YZLateS30Outer001Row1AllOriginalLabelled
import Suite.FranklV22YZLateS30Outer001Row2StripesClosed
import Suite.FranklV22YZLateS30Outer001RowsThreeAndFour

namespace FranklV22YZLateS30Outer001AllOriginalLabelled
open Set Finset
open scoped BigOperators
open FranklV22YZLateS30ActualLabelledOuter (labelledLower)
open FranklV22YZLateS30Outer001FourthRowLastLabelled (accountingRow)
open FranklV22YZLateS30Outer001Row1AllOriginalLabelled (original_row1_all_labelled_histories)
open FranklV22YZLateS30Outer001Row2AdaptiveComponents (original_row2_all_labelled_histories_striped)
open FranklV22YZLateS30Outer001RowsThreeAndFour (original_labelled_064_complete_band)
open FranklV22YZEarlyRawTransfer (sourceT)
open FranklV22YZEarlyTangent (A0)
open FranklV10MaskedConstants (bitEntropy)

/-- S30, original 0.001 row ledger: all four stated fitted domains at
their actual distinct mean floors, over unrestricted finite labelled
histories. This is the original outer row family, not the remaining other
parts of S30/S31 or whole H. -/
theorem original_outer001_all_four_actual_rows {C I : Type*} [Fintype C] [Fintype I]
    (v : C→ℝ) (w z : C→I→ℝ) (m q score : ℝ)
    (hv0 : ∀ j,0≤v j) (hv : ∑ j,v j=1)
    (hw0 : ∀ j i,0≤w j i) (hw : ∀ j,∑ i,w j i=1)
    (hz : ∀ j i,z j i∈Icc (0:ℝ) 1)
    (hm : ∑ j,v j*(∑ i,w j i*z j i)=m)
    (he : ∑ j,v j*(∑ i,w j i*bitEntropy (z j i))=m*A0 q)
    (Q : (q∈Icc (0.622:ℝ) 0.850 ∧ 0.622≤m) ∨
      (q∈Icc (0.850:ℝ) 0.856 ∧ 0.625≤m) ∨
      (q∈Icc (0.850:ℝ) 0.91324 ∧ 0.64≤m))
    (E : (0.295:ℝ)≤m*A0 q)
    (account : labelledLower accountingRow v w z m≤score/sourceT) :
    0<score := by
  rcases Q with ⟨Q,M⟩ | ⟨Q,M⟩ | ⟨Q,M⟩
  · exact original_row1_all_labelled_histories v w z m q score hv0 hv hw0 hw hz hm he Q M E account
  · exact original_row2_all_labelled_histories_striped v w z m q score hv0 hv hw0 hw hz hm he Q M E account
  · exact original_labelled_064_complete_band v w z m q score hv0 hv hw0 hw hz hm he Q M E account

end FranklV22YZLateS30Outer001AllOriginalLabelled
#print axioms FranklV22YZLateS30Outer001AllOriginalLabelled.original_outer001_all_four_actual_rows
