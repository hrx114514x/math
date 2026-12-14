import Suite.FranklV22YZLateS30Row2CellOneCovered
import Suite.FranklV22YZLateS30Row2Cell2Strip0
import Suite.FranklV22YZLateS30Row2Cell2Strip1
import Suite.FranklV22YZLateS30Row2Cell2Strip2
import Suite.FranklV22YZLateS30Row2Cell2Strip3
import Suite.FranklV22YZLateS30Row2Cell3Strip0
import Suite.FranklV22YZLateS30Row2Cell3Strip1
import Suite.FranklV22YZLateS30Row2Cell3Strip2
import Suite.FranklV22YZLateS30Row2Cell3Strip3
import Suite.FranklV22YZLateS30Row2Cell4Strip0
import Suite.FranklV22YZLateS30Row2Cell4Strip1
import Suite.FranklV22YZLateS30Row2Cell4Strip2
import Suite.FranklV22YZLateS30Row2Cell4Strip3
import Suite.FranklV22YZLateS30Row2Cell5Strip0
import Suite.FranklV22YZLateS30Row2Cell5Strip1
import Suite.FranklV22YZLateS30Row2Cell5Strip2
import Suite.FranklV22YZLateS30Row2Cell5Strip3
import Suite.FranklV22YZLateS30Row2Cell6Strip0
import Suite.FranklV22YZLateS30Row2Cell6Strip1
import Suite.FranklV22YZLateS30Row2Cell6Strip2
import Suite.FranklV22YZLateS30Row2Cell6Strip3
import Suite.FranklV22YZLateS30Row2Cell7Strip0
import Suite.FranklV22YZLateS30Row2Cell7Strip1
import Suite.FranklV22YZLateS30Row2Cell7Strip2
import Suite.FranklV22YZLateS30Row2Cell7Strip3
import Suite.FranklV22YZLateS30Row2Cell8Strip0
import Suite.FranklV22YZLateS30Row2Cell8Strip1
import Suite.FranklV22YZLateS30Row2Cell8Strip2
import Suite.FranklV22YZLateS30Row2Cell8Strip3
import Suite.FranklV22YZLateS30Row2Cell9Strip0
import Suite.FranklV22YZLateS30Row2Cell9Strip1
import Suite.FranklV22YZLateS30Row2Cell9Strip2
import Suite.FranklV22YZLateS30Row2Cell9Strip3
import Suite.FranklV22YZLateS30Row2Cell10Strip0
import Suite.FranklV22YZLateS30Row2Cell10Strip1
import Suite.FranklV22YZLateS30Row2Cell10Strip2
import Suite.FranklV22YZLateS30Row2Cell10Strip3
import Suite.FranklV22YZLateS30Row2Cell11Strip0
import Suite.FranklV22YZLateS30Row2Cell11Strip1
import Suite.FranklV22YZLateS30Row2Cell11Strip2
import Suite.FranklV22YZLateS30Row2Cell11Strip3
import Suite.FranklV22YZLateS30Row2Cell12Strip0
import Suite.FranklV22YZLateS30Row2Cell12Strip1
import Suite.FranklV22YZLateS30Row2Cell12Strip2
import Suite.FranklV22YZLateS30Row2Cell12Strip3
import Suite.FranklV22YZLateS30Row2Cell13Strip0
import Suite.FranklV22YZLateS30Row2Cell13Strip1
import Suite.FranklV22YZLateS30Row2Cell13Strip2
import Suite.FranklV22YZLateS30Row2Cell13Strip3
import Suite.FranklV22YZLateS30Row2RemainingTailDiagnostic
import Suite.FranklV22YZLateS30Row2CellZeroLowerDiagnostic
import Suite.FranklV22YZLateS30Row2CellZeroUpperDiagnostic
import Suite.FranklV22YZLateS30Row2AdaptiveUpperA
import Suite.FranklV22YZLateS30Row2AdaptiveUpperB
import Suite.FranklV22YZLateS30Row2AdaptiveUpperC

namespace FranklV22YZLateS30Outer001Row2AdaptiveComponents
open Set Finset
open scoped BigOperators
open FranklV22YZEarlyTangent (A0)
open FranklV10MaskedConstants (bitEntropy)
open FranklV22YZLateS30ActualLabelledOuter (labelledLower)
open FranklV22YZLateS30Outer001FourthRowLastLabelled (accountingRow)
open FranklV22YZEarlyRawTransfer (sourceT)
open FranklV22YZLateS30Outer001Row2Diagnostic
open FranklV22YZLateS30Row2AdaptiveUpper
open FranklV22YZLateS30Row2AdaptiveLower
open FranklV22YZLateS30Row2LowerStrips

theorem all_first_fourteen_upper_striped (i : ℕ) (H : i<14) :
    upperOnly i=true ∨ adaptiveUpper i=true := by
  by_cases Z : i=0
  · subst i
    exact Or.inl tile_zero_upper_exact
  · apply Or.inr
    by_cases A : i<5
    · exact (List.all_eq_true.mp upper_blockA_exact) i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    by_cases B : i<9
    · exact (List.all_eq_true.mp upper_blockB_exact) i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    · exact (List.all_eq_true.mp upper_blockC_exact) i (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

theorem all_first_fourteen_lower_strips (i : ℕ) (H : i<14) :
    (lowerOnly i=true ∨ adaptiveLower i=true) ∨ (∀ j : Fin 4,stripCheck i j=true) := by
  interval_cases i
  · exact Or.inl (Or.inl tile_zero_lower_exact)
  · exact Or.inr actual_cell_one_lower_all_strips
  · apply Or.inr
    intro j
    fin_cases j
    · exact actual_cell_2_strip_0
    · exact actual_cell_2_strip_1
    · exact actual_cell_2_strip_2
    · exact actual_cell_2_strip_3
  · apply Or.inr
    intro j
    fin_cases j
    · exact actual_cell_3_strip_0
    · exact actual_cell_3_strip_1
    · exact actual_cell_3_strip_2
    · exact actual_cell_3_strip_3
  · apply Or.inr
    intro j
    fin_cases j
    · exact actual_cell_4_strip_0
    · exact actual_cell_4_strip_1
    · exact actual_cell_4_strip_2
    · exact actual_cell_4_strip_3
  · apply Or.inr
    intro j
    fin_cases j
    · exact actual_cell_5_strip_0
    · exact actual_cell_5_strip_1
    · exact actual_cell_5_strip_2
    · exact actual_cell_5_strip_3
  · apply Or.inr
    intro j
    fin_cases j
    · exact actual_cell_6_strip_0
    · exact actual_cell_6_strip_1
    · exact actual_cell_6_strip_2
    · exact actual_cell_6_strip_3
  · apply Or.inr
    intro j
    fin_cases j
    · exact actual_cell_7_strip_0
    · exact actual_cell_7_strip_1
    · exact actual_cell_7_strip_2
    · exact actual_cell_7_strip_3
  · apply Or.inr
    intro j
    fin_cases j
    · exact actual_cell_8_strip_0
    · exact actual_cell_8_strip_1
    · exact actual_cell_8_strip_2
    · exact actual_cell_8_strip_3
  · apply Or.inr
    intro j
    fin_cases j
    · exact actual_cell_9_strip_0
    · exact actual_cell_9_strip_1
    · exact actual_cell_9_strip_2
    · exact actual_cell_9_strip_3
  · apply Or.inr
    intro j
    fin_cases j
    · exact actual_cell_10_strip_0
    · exact actual_cell_10_strip_1
    · exact actual_cell_10_strip_2
    · exact actual_cell_10_strip_3
  · apply Or.inr
    intro j
    fin_cases j
    · exact actual_cell_11_strip_0
    · exact actual_cell_11_strip_1
    · exact actual_cell_11_strip_2
    · exact actual_cell_11_strip_3
  · apply Or.inr
    intro j
    fin_cases j
    · exact actual_cell_12_strip_0
    · exact actual_cell_12_strip_1
    · exact actual_cell_12_strip_2
    · exact actual_cell_12_strip_3
  · apply Or.inr
    intro j
    fin_cases j
    · exact actual_cell_13_strip_0
    · exact actual_cell_13_strip_1
    · exact actual_cell_13_strip_2
    · exact actual_cell_13_strip_3

theorem original_row2_all_labelled_histories_striped {C I : Type*} [Fintype C] [Fintype I]
    (v : C→ℝ) (w z : C→I→ℝ) (m q score : ℝ)
    (hv0 : ∀ j,0≤v j) (hv : ∑ j,v j=1)
    (hw0 : ∀ j i,0≤w j i) (hw : ∀ j,∑ i,w j i=1)
    (hz : ∀ j i,z j i∈Icc (0:ℝ) 1)
    (hm : ∑ j,v j*(∑ i,w j i*z j i)=m)
    (he : ∑ j,v j*(∑ i,w j i*bitEntropy (z j i))=m*A0 q)
    (qBand : q∈Icc (0.850:ℝ) 0.856)
    (mFloor : 0.625≤m) (entropyFloor : (0.295:ℝ)≤m*A0 q)
    (account : labelledLower accountingRow v w z m≤score/sourceT) :
    0<score := by
  exact original_row2_labelled_from_strips
    all_first_fourteen_tail_exact all_first_fourteen_lower_strips all_first_fourteen_upper_striped
    v w z m q score hv0 hv hw0 hw hz hm he qBand mFloor entropyFloor account

end FranklV22YZLateS30Outer001Row2AdaptiveComponents
#print axioms FranklV22YZLateS30Outer001Row2AdaptiveComponents.original_row2_all_labelled_histories_striped
