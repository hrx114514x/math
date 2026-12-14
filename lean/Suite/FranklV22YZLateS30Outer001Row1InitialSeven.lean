import Suite.FranklV22YZLateS30Outer001Row1InitialLabelled
import Suite.FranklV22YZLateS30Outer001Row1NextThreeTight

namespace FranklV22YZLateS30Outer001Row1InitialSeven
open Set Finset FranklV22YZIntervals
open scoped BigOperators
open FranklV22YZLateS30Outer001Row1InitialLabelled
open FranklV22YZLateS30Outer001Row1NextThreeTight
open FranklV22YZLateS30Outer001TileParameters (row1 tileAt)
open FranklV22YZLateS30ActualLabelledOuter (labelledLower)
open FranklV22YZLateS30Outer001FourthRowLastLabelled (accountingRow)
open FranklV22YZLateOuterNumerator (roof)
open FranklV22YZEarlyRawTransfer (sourceT)
open FranklV22YZEarlyTangent (A0)
open FranklV10MaskedConstants (bitEntropy)

/-- Seven adjacent original q tiles, including all closed common faces.
The latter three use an alternative certified reciprocal multiplier;
the source history and its original allowance are unchanged. -/
theorem original_row1_initial_seven_actual_labelled_histories
    {C I : Type*} [Fintype C] [Fintype I]
    (v : C→ℝ) (w z : C→I→ℝ) (m q score : ℝ)
    (hv0 : ∀ j,0≤v j) (hv : ∑ j,v j=1)
    (hw0 : ∀ j i,0≤w j i) (hw : ∀ j,∑ i,w j i=1)
    (hz : ∀ j i,z j i∈Icc (0:ℝ) 1)
    (hm : ∑ j,v j*(∑ i,w j i*z j i)=m)
    (he : ∑ j,v j*(∑ i,w j i*bitEntropy (z j i))=m*A0 q)
    (Q : q∈Icc (0.622:ℝ) 0.65525) (Mm : 0.622≤m) (E : (0.295:ℝ)≤m*A0 q)
    (account : labelledLower accountingRow v w z m≤score/sourceT) :
    0<score := by
  have Qi : q∈Ioo (0:ℝ) 1 :=
    ⟨(by norm_num : (0:ℝ)<0.622).trans_le Q.1,Q.2.trans_lt (by norm_num)⟩
  have Qr : q≤(roof:ℝ) := Q.2.trans (by norm_num [roof])
  have Mf : (row1.forced:ℝ)≤m := by simpa only [row1,Rat.cast_ofScientific] using Mm
  have consume {i : ℕ} {a s b : ℚ} (N : (i,a,s,b)∈candidates)
      (W : Holds (tileAt row1 i) q) : 0<score :=
    exact_new_actual_labelled_cell N v w z m q score hv0 hv hw0 hw hz hm he Qi Qr W Mf E account
  by_cases h : q≤0.641
  · exact original_row1_initial_four_actual_labelled_histories v w z m q score
      hv0 hv hw0 hw hz hm he ⟨Q.1,h⟩ Mm account
  · by_cases h4 : q≤0.64575
    · apply consume (i:=4) (a:=0.485) (s:=0.411) (b:=0.2972) (by simp [candidates])
      norm_num [Holds,tileAt,row1] at *
      exact ⟨by linarith only [h],by linarith only [h4]⟩
    · by_cases h5 : q≤0.6505
      · apply consume (i:=5) (a:=0.463) (s:=0.401) (b:=0.2806) (by simp [candidates])
        norm_num [Holds,tileAt,row1] at *
        exact ⟨by linarith only [h4],by linarith only [h5]⟩
      · apply consume (i:=6) (a:=0.481) (s:=0.406) (b:=0.2890) (by simp [candidates])
        norm_num [Holds,tileAt,row1] at *
        exact ⟨by linarith only [h5],by linarith only [Q.2]⟩

end FranklV22YZLateS30Outer001Row1InitialSeven
#print axioms FranklV22YZLateS30Outer001Row1InitialSeven.original_row1_initial_seven_actual_labelled_histories
