import Suite.FranklV22YZLateS30OriginalPaidVerifiedBands
import Suite.FranklV22YZLateS30ActualLabelled136Rows

namespace FranklV22YZLateS30OriginalMixedAllowanceCut
open Set Finset FranklV22YZIntervals
open scoped BigOperators
open FranklV22YZLateS30RawAccount
open FranklV22YZLateS30ActualLabelledOuter (labelledLower)
open FranklV22YZLateS30Outer001FourthRowLastLabelled (accountingRow)
open FranklV22YZLateS30OriginalPaidVerifiedBands (verifiedPaidBand actual_accounting_row_positive)
open FranklV22YZLateOuterRowCoefficients (Row)
open FranklV22YZLateOuterNumerator (physicalOffset)
open FranklV22YZLateS30ActualLabelled136Rows
  (original_B5_outer_allowance136_profileA original_B5_outer_allowance136_profileB)
open FranklV22YZLateAllowance136ActualCompact (profileA profileB)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZEarlyRawTransfer (sourceT)
open FranklV22YZEarlyTangent (A0)
open FranklV10MaskedConstants (bitEntropy)

def paid136row : Row := ⟨0,0,0,0.00136⟩

theorem labelled_allowance_exact {C I : Type*} [Fintype C] [Fintype I]
    (r₁ r₂ : Row) (v : C→ℝ) (w z : C→I→ℝ) (m : ℝ) :
    labelledLower r₂ v w z m =
      labelledLower r₁ v w z m+((r₂.allowance:ℝ)-(r₁.allowance:ℝ))/sourceT := by
  unfold labelledLower physicalOffset
  ring

def verifiedMixedBand (m q : ℝ) : Prop :=
  (verifiedPaidBand m q ∧ (0.295:ℝ)≤m*A0 q) ∨
  (Holds qBandA q ∧ 0.622≤m) ∨
  (Holds qBandB q ∧ 0.625≤m)

theorem verified_mixed_labelled_positive {C I : Type*} [Fintype C] [Fintype I]
    (v : C→ℝ) (w z : C→I→ℝ) (m q : ℝ)
    (V0 : ∀ j,0≤v j) (V1 : ∑ j,v j=1)
    (W0 : ∀ j i,0≤w j i) (W1 : ∀ j,∑ i,w j i=1)
    (Z : ∀ j i,z j i∈Set.Icc (0:ℝ) 1)
    (Mean : ∑ j,v j*(∑ i,w j i*z j i)=m)
    (Fit : ∑ j,v j*(∑ i,w j i*bitEntropy (z j i))=m*A0 q)
    (Band : verifiedMixedBand m q) :
    0<labelledLower paid136row v w z m := by
  have T : 0<sourceT := by norm_num [sourceT]
  let P := labelledLower paid136row v w z m
  have AP : P≤(sourceT*P)/sourceT := by
    rw [mul_comm sourceT, mul_div_cancel_right₀ _ T.ne']
  rcases Band with ⟨I,E⟩|⟨I,M⟩|⟨I,M⟩
  · have X := actual_accounting_row_positive v w z m q V0 V1 W0 W1 Z Mean Fit I E
    rw [labelled_allowance_exact accountingRow]
    exact add_pos_of_pos_of_nonneg X (by norm_num [paid136row,accountingRow,sourceT,Rat.cast_ofScientific])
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
verified .001 bands and both .00136 profiles, without imposing a uniform
profile at all cuts. Exact legitimate allowance transport is what permits
mixing these bands before averaging, not a new numerical certificate. -/
theorem actual_score_on_mixed_verified_bands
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
    (Band : ∀ b,verifiedMixedBand m (q b))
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
  exact (verified_mixed_labelled_positive (v b) (w b) (z b) m (q b)
    (V0 b) (V1 b) (W0 b) (W1 b) (Z b) (Mean b) (Fit b) (Band b)).le

end FranklV22YZLateS30OriginalMixedAllowanceCut
#print axioms FranklV22YZLateS30OriginalMixedAllowanceCut.labelled_allowance_exact
#print axioms FranklV22YZLateS30OriginalMixedAllowanceCut.actual_score_on_mixed_verified_bands
