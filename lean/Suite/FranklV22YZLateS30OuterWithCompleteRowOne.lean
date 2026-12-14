import Suite.FranklV22YZLateS30OriginalMixedAllowanceCut
import Suite.FranklV22YZLateS30Outer001Row1AllOriginalLabelled

namespace FranklV22YZLateS30OuterWithCompleteRowOne
open Set Finset
open scoped BigOperators
open FranklV22YZLateS30RawAccount
open FranklV22YZLateS30OriginalMixedAllowanceCut
open FranklV22YZLateS30ActualLabelledOuter (labelledLower)
open FranklV22YZLateS30Outer001FourthRowLastLabelled (accountingRow)
open FranklV22YZLateS30Outer001Row1AllOriginalLabelled (original_row1_all_labelled_histories)
open FranklV22YZEarlyRawTransfer (sourceT)
open FranklV22YZEarlyTangent (A0)
open FranklV10MaskedConstants (bitEntropy)

def provedBand (m q : ℝ) : Prop :=
  verifiedMixedBand m q ∨ (q∈Set.Icc (0.622:ℝ) 0.850 ∧ 0.622≤m ∧ (0.295:ℝ)≤m*A0 q)

theorem proved_band_labelled_positive {C I : Type*} [Fintype C] [Fintype I]
    (v : C→ℝ) (w z : C→I→ℝ) (m q : ℝ)
    (V0 : ∀ j,0≤v j) (V1 : ∑ j,v j=1)
    (W0 : ∀ j i,0≤w j i) (W1 : ∀ j,∑ i,w j i=1)
    (Z : ∀ j i,z j i∈Set.Icc (0:ℝ) 1)
    (Mean : ∑ j,v j*(∑ i,w j i*z j i)=m)
    (Fit : ∑ j,v j*(∑ i,w j i*bitEntropy (z j i))=m*A0 q)
    (Band : provedBand m q) :
    0<labelledLower paid136row v w z m := by
  rcases Band with Mixed | ⟨Q,M,E⟩
  · exact verified_mixed_labelled_positive v w z m q V0 V1 W0 W1 Z Mean Fit Mixed
  · let P := labelledLower accountingRow v w z m
    have T : 0<sourceT := by norm_num [sourceT]
    have A : labelledLower accountingRow v w z m≤(sourceT*P)/sourceT := by
      change P≤(sourceT*P)/sourceT
      rw [mul_comm sourceT,mul_div_cancel_right₀ _ T.ne']
    have HS := original_row1_all_labelled_histories v w z m q (sourceT*P)
      V0 V1 W0 W1 Z Mean Fit Q M E A
    have PP : 0<P := pos_of_mul_pos_left (by simpa only [mul_comm sourceT P] using HS) T.le
    rw [labelled_allowance_exact accountingRow]
    exact add_pos_of_pos_of_nonneg PP (by norm_num [paid136row,accountingRow,sourceT,Rat.cast_ofScientific])

/-- All of original .001 row 1, the other verified .001 bands and both
literal .00136 profiles now plug into the actual B.18 outer score. It
still requires the original receiver laws and paid terms, not a
global H or exterior comparison. -/
theorem actual_outer_score_with_complete_row1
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
    (Band : ∀ b,provedBand m (q b))
    (RV : ∀ b,0≤recv b) (Mask : ∀ b,0≤mask b) (Pool : 0≤pooled) :
    0<lateScore m (∑ b,Λ b*historyVar (v b) (w b) (z b) m)
      (∑ b,Λ b*cutDelta (R b) (z b) m)
      (∑ b,Λ b*historyHinge (v b) (w b) (z b))
      (∑ b,Λ b*recv b) (∑ b,Λ b*mask b) pooled+0.00145 := by
  have Allow : (paid136row.allowance:ℝ)≤0.00136 := by norm_num [paid136row,Rat.cast_ofScientific]
  refine original_outer_late_score_positive paid136row Λ v w z R m recv mask pooled
    M MU Allow N0 N1 V0 V1 W0 W1 Z Mean RV Mask Pool ?_
  intro b
  exact (proved_band_labelled_positive (v b) (w b) (z b) m (q b)
    (V0 b) (V1 b) (W0 b) (W1 b) (Z b) (Mean b) (Fit b) (Band b)).le

end FranklV22YZLateS30OuterWithCompleteRowOne
#print axioms FranklV22YZLateS30OuterWithCompleteRowOne.actual_outer_score_with_complete_row1
