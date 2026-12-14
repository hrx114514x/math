import Suite.FranklV22YZLateFirstOuterFourRateNative
import Suite.FranklV22YZLateS30Outer001FourthRowLastLabelled

namespace FranklV22YZLateS30Outer001Row1InitialLabelled
open Set Finset
open scoped BigOperators
open FranklV22YZLateFirstOuterFourRateNative (actual_first_four_rate_tiles)
open FranklV22YZLateFirstOuterConfig (compareM compareTau trueIndependent trueEntropyPrice)
open FranklV22YZLateFirstOuterAlternate (altEta)
open FranklV22YZLateS30Outer001TileParameters (admissible admissible_sound)
open FranklV22YZLateS30Original001LabelledConsumer
open FranklV22YZLateS30ActualLabelledOuter (labelledLower)
open FranklV22YZLateS30Outer001FourthRowLastLabelled (accountingRow)
open FranklV22YZLateOuterRowCoefficients (Row)
open FranklV22YZLateOuterNumerator (roof normalizedTail physical_offset_exact)
open FranklV22YZLateOuterMeanTransport (normalizedFormula)
open FranklV22YZLateS30FinitePaidMean (actualNormalizedFormula)
open FranklV22YZEarlyRawTransfer (sourceT)
open FranklV22YZEarlyTangent (A0)
open FranklV10MaskedConstants (bitEntropy)

def prefixRow : Row := ⟨compareM,compareTau,altEta,0.001⟩
theorem prefix_admissible : admissible prefixRow=true := by native_decide

/-- The first four original Row 1 q intervals, as one genuine closed
continuous span. The chosen lower comparison root is independent of the
unpriced original local-history account. -/
theorem original_row1_initial_four_actual_labelled_histories {C I : Type*} [Fintype C] [Fintype I]
    (v : C→ℝ) (w z : C→I→ℝ) (m q score : ℝ)
    (hv0 : ∀ j,0≤v j) (hv : ∑ j,v j=1)
    (hw0 : ∀ j i,0≤w j i) (hw : ∀ j,∑ i,w j i=1)
    (hz : ∀ j i,z j i∈Icc (0:ℝ) 1)
    (hm : ∑ j,v j*(∑ i,w j i*z j i)=m)
    (he : ∑ j,v j*(∑ i,w j i*bitEntropy (z j i))=m*A0 q)
    (Q : q∈Icc (0.622:ℝ) 0.641)
    (Mm : 0.622≤m)
    (account : labelledLower accountingRow v w z m≤score/sourceT) :
    0<score := by
  obtain ⟨Mp,Tau,_,D0,Rad,_,_,_,_,_⟩ := admissible_sound prefix_admissible
  have Qp : q∈Ioo (0:ℝ) 1 :=
    ⟨(by norm_num : (0:ℝ)<0.622).trans_le Q.1,Q.2.trans_lt (by norm_num)⟩
  have Qr : q≤(roof:ℝ) := Q.2.trans (by norm_num [roof])
  apply original_allowance001_labelled_law_from_actual_tile prefixRow v w z m q score
    hv0 hv hw0 hw hz hm he Qp Qr (by norm_num [prefixRow,compareM])
    (by simpa only [prefixRow,compareM,Rat.cast_ofScientific] using Mm) rfl Tau D0 Rad
  · intro p x P S X Fit Cap
    have H := actual_first_four_rate_tiles p x q Q.1 Q.2 P S X Fit Cap
    have Mcompare : (compareM:ℝ)∈Ioo (0:ℝ) 1 := Mp
    have mo : FranklV22YZLateOuterNumerator.offset (0.001:ℚ) (compareM:ℝ)=
        FranklV22YZLateOuterNumerator.physicalOffset (0.001:ℝ) (compareM:ℝ) := by
      simpa only [Rat.cast_ofScientific] using physical_offset_exact Mcompare.1 Mcompare.2 0.001
    rw [←mo] at H
    have H' : (0.001:ℝ)<actualNormalizedFormula prefixRow p x q (prefixRow.m:ℝ) := by
      unfold actualNormalizedFormula normalizedFormula normalizedTail
      unfold trueEntropyPrice at H
      simp only [prefixRow]
      change (0.001:ℝ)<_
      unfold trueIndependent at H
      unfold FranklV22YZLateOuterFittedScore.indepWeight
      convert H using 1 <;> ring
    exact (by norm_num : (0:ℝ)≤0.001).trans_lt H'
  · simpa only [labelledLower,prefixRow,accountingRow] using account

end FranklV22YZLateS30Outer001Row1InitialLabelled
#print axioms FranklV22YZLateS30Outer001Row1InitialLabelled.original_row1_initial_four_actual_labelled_histories
