import Suite.FranklV22YZLateS30RawAccountFinish
import Suite.FranklV22YZLateS30Outer001RowsThreeAndFour
import Suite.FranklV22YZLateS30Outer001Row1Cells7To23Consumer
import Suite.FranklV22YZLateS30Row2LastTwoLabelledBridge

namespace FranklV22YZLateS30OriginalPaidVerifiedBands
open Set Finset
open scoped BigOperators
open FranklV22YZLateS30RawAccount
open FranklV22YZLateS30ActualLabelledOuter (labelledLower)
open FranklV22YZLateS30Outer001FourthRowLastLabelled (accountingRow)
open FranklV22YZLateS30Outer001RowsThreeAndFour (original_labelled_064_complete_band)
open FranklV22YZLateS30Outer001Row1Cells7To23Consumer (original_row1_initial_24_actual_labelled)
open FranklV22YZLateS30Row2LastTwoLabelledBridge (original_last_two_row2_labelled_histories)
open FranklV22YZEarlyRawTransfer (sourceT)
open FranklV22YZEarlyTangent (A0)
open FranklV10MaskedConstants (bitEntropy)

/-- Only the already closed original .001 positive labelled subranges. The
unknown Row1 remainder, Row2 prefix and distinct allowance family are not
identified with these verified cases. -/
def verifiedPaidBand (m q : ℝ) : Prop :=
  (q∈Set.Icc (0.622:ℝ) 0.736 ∧ 0.622≤m) ∨
  (q∈Set.Icc (0.85525:ℝ) 0.856 ∧ 0.625≤m) ∨
  (q∈Set.Icc (0.850:ℝ) 0.91324 ∧ 0.64≤m)

theorem actual_accounting_row_positive
    {C I : Type*} [Fintype C] [Fintype I]
    (v : C→ℝ) (w z : C→I→ℝ) (m q : ℝ)
    (V0 : ∀ j,0≤v j) (V1 : ∑ j,v j=1)
    (W0 : ∀ j i,0≤w j i) (W1 : ∀ j,∑ i,w j i=1)
    (Z : ∀ j i,z j i∈Icc (0:ℝ) 1)
    (Mean : ∑ j,v j*(∑ i,w j i*z j i)=m)
    (Fit : ∑ j,v j*(∑ i,w j i*bitEntropy (z j i))=m*A0 q)
    (Band : verifiedPaidBand m q) (Entropy : (0.295:ℝ)≤m*A0 q) :
    0<labelledLower accountingRow v w z m := by
  let p := labelledLower accountingRow v w z m
  let score := sourceT*p
  have T : 0<sourceT := by norm_num [sourceT]
  have Acc : labelledLower accountingRow v w z m≤score/sourceT := by
    change p≤(sourceT*p)/sourceT
    rw [mul_comm sourceT, mul_div_cancel_right₀ _ T.ne']
  have H : 0<score := by
    rcases Band with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    · exact original_row1_initial_24_actual_labelled v w z m q score V0 V1 W0 W1 Z
        Mean Fit a b Entropy Acc
    · exact original_last_two_row2_labelled_histories v w z m q score V0 V1 W0 W1 Z
        Mean Fit a b Entropy Acc
    · exact original_labelled_064_complete_band v w z m q score V0 V1 W0 W1 Z
        Mean Fit a b Entropy Acc
  by_contra! N
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos T.le N)) H

/-- The actual outer paid B.18 score where every cut is in a verified
.001 band. No abstract labelled-positive premise: it follows from each
cut's actual common fit and entropy. Physical receiver fibre laws and
nonnegative receiving, mask and pooled payments remain visible. -/
theorem actual_outer_score_positive_on_verified_bands
    {K C I J : Type*} [Fintype K] [Fintype C] [Fintype I] [Fintype J]
    (Λ : K→ℝ) (v : K→C→ℝ) (w z : K→C→I→ℝ) (q : K→ℝ)
    (R : ∀ b,ReceiverFiber (J:=J) (v b) (w b))
    (m : ℝ) (recv mask : K→ℝ) (pooled : ℝ)
    (M : 0.6112≤m) (MU : m<1)
    (N0 : ∀ b,0≤Λ b) (N1 : ∑ b,Λ b=1)
    (V0 : ∀ b j,0≤v b j) (V1 : ∀ b,∑ j,v b j=1)
    (W0 : ∀ b j i,0≤w b j i) (W1 : ∀ b j,∑ i,w b j i=1)
    (Z : ∀ b j i,z b j i∈Icc (0:ℝ) 1)
    (Mean : ∀ b,∑ j,v b j*(∑ i,w b j i*z b j i)=m)
    (Fit : ∀ b,∑ j,v b j*(∑ i,w b j i*bitEntropy (z b j i))=m*A0 (q b))
    (Band : ∀ b,verifiedPaidBand m (q b))
    (E : ∀ b,(0.295:ℝ)≤m*A0 (q b))
    (RV : ∀ b,0≤recv b) (Mask : ∀ b,0≤mask b) (Pool : 0≤pooled) :
    0<lateScore m (∑ b,Λ b*historyVar (v b) (w b) (z b) m)
      (∑ b,Λ b*cutDelta (R b) (z b) m)
      (∑ b,Λ b*historyHinge (v b) (w b) (z b))
      (∑ b,Λ b*recv b) (∑ b,Λ b*mask b) pooled+0.00145 := by
  have Allow : (accountingRow.allowance:ℝ)≤0.00136 := by
    norm_num [accountingRow,Rat.cast_ofScientific]
  refine original_outer_late_score_positive accountingRow Λ v w z R m recv mask pooled
    M MU Allow N0 N1 V0 V1 W0 W1 Z Mean RV Mask Pool ?_
  intro b
  exact (actual_accounting_row_positive (v b) (w b) (z b) m (q b)
    (V0 b) (V1 b) (W0 b) (W1 b) (Z b) (Mean b) (Fit b) (Band b) (E b)).le

end FranklV22YZLateS30OriginalPaidVerifiedBands
#print axioms FranklV22YZLateS30OriginalPaidVerifiedBands.actual_accounting_row_positive
#print axioms FranklV22YZLateS30OriginalPaidVerifiedBands.actual_outer_score_positive_on_verified_bands
