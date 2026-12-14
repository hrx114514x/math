import Suite.FranklV22YZLateS30ActualLabelledOuter
import Suite.FranklV22YZLateS30AAllActualFitted
import Suite.FranklV22YZLateS30BAllActualFitted
import Suite.FranklV22YZLateAllowance136ClosedExtendedSmallRate

namespace FranklV22YZLateS30ActualLabelled136Rows
open Real Set Finset FranklV22YZIntervals
open scoped BigOperators
open FranklV10MaskedConstants (bitEntropy)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZEarlyRawTransfer (sourceT)
open FranklV22YZLateS30ActualLabelledOuter (labelledLower original_allowance136_labelled_law)
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateAllowance136ClosedExtendedSmallRate (native_A_coarse native_B_coarse)
open FranklV22YZLateAllowance136TailCoverage (coarseRowCheck_sound)
open FranklV22YZLateOuterNumerator (roof)
open FranklV22YZLateFirstOuterConfig (trueDelta)

theorem original_B5_outer_allowance136_profileA {C I : Type*} [Fintype C] [Fintype I]
    (v : C→ℝ) (w z : C→I→ℝ) (m q score : ℝ)
    (hv0 : ∀ j,0≤v j) (hv : ∑ j,v j=1)
    (hw0 : ∀ j i,0≤w j i) (hw : ∀ j,∑ i,w j i=1)
    (hz : ∀ j i,z j i∈Set.Icc (0:ℝ) 1)
    (hm : ∑ j,v j*(∑ i,w j i*z j i)=m)
    (he : ∑ j,v j*(∑ i,w j i*bitEntropy (z j i))=m*A0 q)
    (Q : Holds qBandA q) (Mfloor : (0.622:ℝ)≤m)
    (account : labelledLower profileA v w z m≤score/sourceT) :
    0<score := by
  have QB : q∈Set.Icc (0.85:ℝ) 0.85225 := by simpa only [Holds,qBandA,Rat.cast_ofScientific] using Q
  have Q0 : q∈Set.Ioo (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.85).trans_le QB.1,QB.2.trans_lt (by norm_num)⟩
  have QR : q≤(roof:ℝ) := QB.2.trans (by norm_num [roof,Rat.cast_ofScientific])
  have M0 : (profileA.m:ℝ)∈Set.Ioo 0 1 := by norm_num [profileA,Rat.cast_ofScientific]
  obtain ⟨_,_,_,_,_,_,D0,D1⟩ := coarseRowCheck_sound M0 native_A_coarse
  have R : 0<(profileA.m:ℝ)^2*(profileA.tau:ℝ)^2-trueDelta*0.09 := by
    norm_num [profileA,Rat.cast_ofScientific]
    linarith only [D1]
  exact original_allowance136_labelled_law profileA v w z m q score hv0 hv hw0 hw hz hm he Q0 QR
    (by norm_num [profileA,Rat.cast_ofScientific]) (by simpa only [profileA,Rat.cast_ofScientific] using Mfloor)
    rfl (by norm_num [profileA,Rat.cast_ofScientific]) (by norm_num [profileA,Rat.cast_ofScientific])
    D0 R native_A_coarse
    (fun X XY Y W FIT => FranklV22YZLateS30AAllActualFitted.actual_136_A_all_sorted_fitted Q X XY Y W FIT)
    account

#print axioms original_B5_outer_allowance136_profileA

theorem original_B5_outer_allowance136_profileB {C I : Type*} [Fintype C] [Fintype I]
    (v : C→ℝ) (w z : C→I→ℝ) (m q score : ℝ)
    (hv0 : ∀ j,0≤v j) (hv : ∑ j,v j=1)
    (hw0 : ∀ j i,0≤w j i) (hw : ∀ j,∑ i,w j i=1)
    (hz : ∀ j i,z j i∈Set.Icc (0:ℝ) 1)
    (hm : ∑ j,v j*(∑ i,w j i*z j i)=m)
    (he : ∑ j,v j*(∑ i,w j i*bitEntropy (z j i))=m*A0 q)
    (Q : Holds qBandB q) (Mfloor : (0.625:ℝ)≤m)
    (account : labelledLower profileB v w z m≤score/sourceT) :
    0<score := by
  have QB : q∈Set.Icc (0.856:ℝ) 0.8595 := by simpa only [Holds,qBandB,Rat.cast_ofScientific] using Q
  have Q0 : q∈Set.Ioo (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<0.856).trans_le QB.1,QB.2.trans_lt (by norm_num)⟩
  have QR : q≤(roof:ℝ) := QB.2.trans (by norm_num [roof,Rat.cast_ofScientific])
  have M0 : (profileB.m:ℝ)∈Set.Ioo 0 1 := by norm_num [profileB,Rat.cast_ofScientific]
  obtain ⟨_,_,_,_,_,_,D0,D1⟩ := coarseRowCheck_sound M0 native_B_coarse
  have R : 0<(profileB.m:ℝ)^2*(profileB.tau:ℝ)^2-trueDelta*0.09 := by
    norm_num [profileB,Rat.cast_ofScientific]
    linarith only [D1]
  exact original_allowance136_labelled_law profileB v w z m q score hv0 hv hw0 hw hz hm he Q0 QR
    (by norm_num [profileB,Rat.cast_ofScientific]) (by simpa only [profileB,Rat.cast_ofScientific] using Mfloor)
    rfl (by norm_num [profileB,Rat.cast_ofScientific]) (by norm_num [profileB,Rat.cast_ofScientific])
    D0 R native_B_coarse
    (fun X XY Y W FIT => FranklV22YZLateS30BAllActualFitted.actual_136_B_all_sorted_fitted Q X XY Y W FIT)
    account

#print axioms original_B5_outer_allowance136_profileB

end FranklV22YZLateS30ActualLabelled136Rows
