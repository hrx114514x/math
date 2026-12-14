import Suite.FranklV22YZLateS30Outer001Row1Cells7To23Consumer
import Suite.FranklV22YZLateS30Outer001Row1Tiles24To35Consumer

namespace FranklV22YZLateS30Outer001Row1Initial36
open Set Finset
open scoped BigOperators
open FranklV22YZLateS30Outer001Row1Cells7To23Consumer (original_row1_initial_24_actual_labelled)
open FranklV22YZLateS30Outer001Row1Tiles24To35 (original_row1_24_to_35_actual_labelled)
open FranklV22YZLateS30ActualLabelledOuter (labelledLower)
open FranklV22YZLateS30Outer001FourthRowLastLabelled (accountingRow)
open FranklV22YZEarlyRawTransfer (sourceT)
open FranklV22YZEarlyTangent (A0)
open FranklV10MaskedConstants (bitEntropy)

theorem original_row1_initial_36_actual_labelled {C I : Type*} [Fintype C] [Fintype I]
    (v : C→ℝ) (w z : C→I→ℝ) (m q score : ℝ)
    (hv0 : ∀ j,0≤v j) (hv : ∑ j,v j=1)
    (hw0 : ∀ j i,0≤w j i) (hw : ∀ j,∑ i,w j i=1)
    (hz : ∀ j i,z j i∈Icc (0:ℝ) 1)
    (hm : ∑ j,v j*(∑ i,w j i*z j i)=m)
    (he : ∑ j,v j*(∑ i,w j i*bitEntropy (z j i))=m*A0 q)
    (Q : q∈Icc (0.622:ℝ) 0.793) (M : 0.622≤m) (E : (0.295:ℝ)≤m*A0 q)
    (account : labelledLower accountingRow v w z m≤score/sourceT) :
    0<score := by
  rcases le_total q (0.736:ℝ) with L|R
  · exact original_row1_initial_24_actual_labelled v w z m q score
      hv0 hv hw0 hw hz hm he ⟨Q.1,L⟩ M E account
  · exact original_row1_24_to_35_actual_labelled v w z m q score
      hv0 hv hw0 hw hz hm he ⟨R,Q.2⟩ M E account

end FranklV22YZLateS30Outer001Row1Initial36
#print axioms FranklV22YZLateS30Outer001Row1Initial36.original_row1_initial_36_actual_labelled
