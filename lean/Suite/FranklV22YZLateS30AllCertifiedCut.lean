import Suite.FranklV22YZLateS30OriginalMixedAllowanceCut
import Suite.FranklV22YZLateS30Outer001AllOriginalLabelled
import Suite.FranklV22YZLateS30ActualLabelled136Rows

namespace FranklV22YZLateS30AllCertifiedCut
open Set Finset FranklV22YZIntervals
open scoped BigOperators
open FranklV22YZLateS30RawAccount
open FranklV22YZLateS30ActualLabelledOuter (labelledLower)
open FranklV22YZLateS30Outer001FourthRowLastLabelled (accountingRow)
open FranklV22YZLateS30OriginalMixedAllowanceCut (paid136row labelled_allowance_exact)
open FranklV22YZLateS30Outer001AllOriginalLabelled (original_outer001_all_four_actual_rows)
open FranklV22YZLateOuterRowCoefficients (Row)
open FranklV22YZLateOuterNumerator (physicalOffset)
open FranklV22YZLateS30ActualLabelled136Rows
  (original_B5_outer_allowance136_profileA original_B5_outer_allowance136_profileB)
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZEarlyRawTransfer (sourceT)
open FranklV22YZEarlyTangent (A0)
open FranklV10MaskedConstants (bitEntropy)

/-- The complete original outer .001 row family, at the original mean floors. -/
def originalOuter001Band (m q : ℝ) : Prop :=
  (q∈Icc (0.622:ℝ) 0.850 ∧ 0.622≤m) ∨
  (q∈Icc (0.850:ℝ) 0.856 ∧ 0.625≤m) ∨
  (q∈Icc (0.850:ℝ) 0.91324 ∧ 0.64≤m)

/-- Includes every checked .001 row and both checked .00136 profiles.
Different actual public cuts may belong to different rows or profiles. -/
def fullMixedBand (m q : ℝ) : Prop :=
  (originalOuter001Band m q ∧ (0.295:ℝ)≤m*A0 q) ∨
  (Holds qBandA q ∧ 0.622≤m) ∨
  (Holds qBandB q ∧ 0.625≤m)

theorem full_mixed_labelled_positive {C I : Type*} [Fintype C] [Fintype I]
    (v : C→ℝ) (w z : C→I→ℝ) (m q : ℝ)
    (V0 : ∀ j,0≤v j) (V1 : ∑ j,v j=1)
    (W0 : ∀ j i,0≤w j i) (W1 : ∀ j,∑ i,w j i=1)
    (Z : ∀ j i,z j i∈Set.Icc (0:ℝ) 1)
    (Mean : ∑ j,v j*(∑ i,w j i*z j i)=m)
    (Fit : ∑ j,v j*(∑ i,w j i*bitEntropy (z j i))=m*A0 q)
    (Band : fullMixedBand m q) :
    0<labelledLower paid136row v w z m := by
  have T : 0<sourceT := by norm_num [sourceT]
  let P := labelledLower paid136row v w z m
  have AP : P≤(sourceT*P)/sourceT := by
    rw [mul_comm sourceT, mul_div_cancel_right₀ _ T.ne']
  rcases Band with ⟨I,E⟩|⟨I,M⟩|⟨I,M⟩
  · let Y := labelledLower accountingRow v w z m
    have AC : labelledLower accountingRow v w z m ≤ (sourceT*Y)/sourceT := by
      change Y ≤ (sourceT*Y)/sourceT
      rw [mul_comm sourceT, mul_div_cancel_right₀ _ T.ne']
    have X := original_outer001_all_four_actual_rows v w z m q (sourceT*Y)
      V0 V1 W0 W1 Z Mean Fit I E AC
    have YY : 0<Y := pos_of_mul_pos_left (by simpa only [mul_comm sourceT Y] using X) T.le
    rw [labelled_allowance_exact accountingRow]
    exact add_pos_of_pos_of_nonneg YY (by norm_num [paid136row,accountingRow,sourceT,Rat.cast_ofScientific])
  · have E : labelledLower profileA v w z m=P := by
      change labelledLower profileA v w z m=labelledLower paid136row v w z m
      rw [labelled_allowance_exact paid136row]
      norm_num [paid136row,profileA]
    have H := original_B5_outer_allowance136_profileA v w z m q (sourceT*P)
      V0 V1 W0 W1 Z Mean Fit I M (by rw [E]; exact AP)
    exact pos_of_mul_pos_left (by simpa only [mul_comm sourceT P] using H) T.le
  · have E : labelledLower profileB v w z m=P := by
      change labelledLower profileB v w z m=labelledLower paid136row v w z m
      rw [labelled_allowance_exact paid136row]
      norm_num [paid136row,profileB]
    have H := original_B5_outer_allowance136_profileB v w z m q (sourceT*P)
      V0 V1 W0 W1 Z Mean Fit I M (by rw [E]; exact AP)
    exact pos_of_mul_pos_left (by simpa only [mul_comm sourceT P] using H) T.le

/-- The same literal public-cut B.18 score admits the union of the original
complete original .001 row family and both .00136 profiles, without imposing a uniform
profile at all cuts. Exact legitimate allowance transport is what permits
mixing these bands before averaging, not a new numerical certificate. -/
theorem actual_score_on_full_certified_bands
    {K C I J : Type*} [Fintype K] [Fintype C] [Fintype I] [Fintype J]
    (Λ : K→ℝ) (v : K→C→ℝ) (w z : K→C→I→ℝ) (q : K→ℝ)
    (R : ∀ b,ReceiverFiber (J:=J) (v b) (w b))
    (m : ℝ) (recv mask : K→ℝ) (pooled : ℝ)
    (M : 0.6112≤m) (MU : m<1)
    (N0 : ∀ b,0≤Λ b) (N1 : ∑ b,Λ b=1)
    (V0 : ∀ b j,0≤v b j) (V1 : ∀ b,∑ j,v b j=1)
    (W0 : ∀ b j i,0≤w b j i) (W1 : ∀ b j,∑ i,w b j i=1)
    (Z : ∀ b j i,z b j i∈Set.Icc (0:ℝ) 1)
    (Mean : ∀ b,∑ j,v b j*(∑ i,w b j i*z b j i)=m)
    (Fit : ∀ b,∑ j,v b j*(∑ i,w b j i*bitEntropy (z b j i))=m*A0 (q b))
    (Band : ∀ b,fullMixedBand m (q b))
    (RV : ∀ b,0≤recv b) (Mask : ∀ b,0≤mask b) (Pool : 0≤pooled) :
    0<lateScore m (∑ b,Λ b*historyVar (v b) (w b) (z b) m)
      (∑ b,Λ b*cutDelta (R b) (z b) m)
      (∑ b,Λ b*historyHinge (v b) (w b) (z b))
      (∑ b,Λ b*recv b) (∑ b,Λ b*mask b) pooled+0.00145 := by
  have Allow : (paid136row.allowance:ℝ)≤0.00136 := by
    norm_num [paid136row,Rat.cast_ofScientific]
  refine original_outer_late_score_positive paid136row Λ v w z R m recv mask pooled
    M MU Allow N0 N1 V0 V1 W0 W1 Z Mean RV Mask Pool ?_
  intro b
  exact (full_mixed_labelled_positive (v b) (w b) (z b) m (q b)
    (V0 b) (V1 b) (W0 b) (W1 b) (Z b) (Mean b) (Fit b) (Band b)).le

end FranklV22YZLateS30AllCertifiedCut
#print axioms FranklV22YZLateS30AllCertifiedCut.full_mixed_labelled_positive
#print axioms FranklV22YZLateS30AllCertifiedCut.actual_score_on_full_certified_bands
