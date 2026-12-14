import Suite.FranklV22YZLateS30Outer001RowAssembly
import Suite.FranklV22YZLateS30Outer001FourthRowLastTile

namespace FranklV22YZLateS30Outer001FourthRowLastLabelled
open Set Finset FranklV22YZIntervals
open scoped BigOperators
open FranklV22YZLateS30Outer001TileParameters
open FranklV22YZLateS30Outer001DirectedAffine (check)
open FranklV22YZLateS30Outer001FourthRowLastTile
open FranklV22YZLateS30Original001LabelledConsumer
open FranklV22YZLateS30ActualLabelledOuter (labelledLower)
open FranklV22YZLateOuterRowCoefficients (Row)
open FranklV22YZLateOuterNumerator (roof)
open FranklV22YZEarlyRawTransfer (sourceT)
open FranklV22YZEarlyTangent (A0)
open FranklV10MaskedConstants (bitEntropy)

def accountingRow : Row := ⟨0,0,0,0.001⟩

/-- The actual B.5 raw history inequality for the final (index 23) q-cell
of original fourth row. The recorded local history lower bound is retained;
the proof does not assume any numerical two-atom or affine validity. -/
theorem actual_fourth_row_last_tile_labelled_history {C I : Type*} [Fintype C] [Fintype I]
    (v : C→ℝ) (w z : C→I→ℝ) (m q score : ℝ)
    (hv0 : ∀ j,0≤v j) (hv : ∑ j,v j=1)
    (hw0 : ∀ j i,0≤w j i) (hw : ∀ j,∑ i,w j i=1)
    (hz : ∀ j i,z j i∈Icc (0:ℝ) 1)
    (hm : ∑ j,v j*(∑ i,w j i*z j i)=m)
    (he : ∑ j,v j*(∑ i,w j i*bitEntropy (z j i))=m*A0 q)
    (HQ : Holds Q q) (M : 0.6112≤m) (MF : (row4.forced:ℝ)≤m) (E : (0.295:ℝ)≤m*A0 q)
    (account : labelledLower accountingRow v w z m≤score/sourceT) :
    0<score := by
  obtain ⟨r,Hr⟩ := actual_fourth_row_last_tile_has_constructed_row
  have L : (Q.lo:ℝ)∈Ioc (0:ℝ) 1 := by norm_num [Q,tileAt,row4,Set.mem_Ioc]
  have U : (Q.hi:ℝ)=(roof:ℝ) := by norm_num [Q,tileAt,row4,roof]
  have roof1 : (roof:ℝ)<1 := by norm_num [roof]
  have Qi : q∈Ioo (0:ℝ) 1 :=
    ⟨L.1.trans_le HQ.1,(HQ.2.trans_eq U).trans_lt roof1⟩
  have ml := build_mean_le Hr L ⟨Qi.1,Qi.2.le⟩ HQ M MF E
  obtain ⟨Ea,F,_⟩ := build_fixes_allowance_and_floor Hr
  have checked : check r Q 0.5 (-0.11) 0.05 12=true := by
    have H := actual_fourth_row_last_tile_numeric
    unfold fullCheck at H
    simpa only [Hr] using H
  have adm : admissible r=true := by
    unfold check at checked
    exact (Bool.and_eq_true_iff.mp checked).1
  obtain ⟨_,Tau,_,D0,Rad,_,_,_,_,_⟩ := admissible_sound adm
  have acc : labelledLower r v w z m≤score/sourceT := by
    simpa only [labelledLower,Ea,accountingRow] using account
  apply original_allowance001_labelled_law_from_actual_tile r v w z m q score
    hv0 hv hw0 hw hz hm he Qi (HQ.2.trans_eq U) F ml Ea Tau D0 Rad _ acc
  intro p x P S X Fit Cap
  exact (by norm_num : (0:ℝ)≤0.05).trans_lt (actual_fourth_row_last_tile_finite p x q Hr HQ P S X Fit Cap)

end FranklV22YZLateS30Outer001FourthRowLastLabelled
#print axioms FranklV22YZLateS30Outer001FourthRowLastLabelled.actual_fourth_row_last_tile_labelled_history
