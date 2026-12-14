import Suite.FranklV22YZLateS30Row2AdaptiveLowerBase
import Suite.FranklV22YZLateS30Outer001Row2Diagnostic
import Suite.FranklV22YZLateS30Row2AdaptiveUpperBase
import Suite.FranklV22YZLateS30Row2LastTwoLabelledBridge
import Suite.FranklV22YZLateS30Outer001RepricedPairRowAssembly
import Suite.FranklV22YZLateS30Outer001PairTail

namespace FranklV22YZLateS30Outer001Row2AdaptiveComponents
open Set Finset FranklV22YZIntervals
open scoped BigOperators
open FranklV22YZLateS30Outer001TileParameters
open FranklV22YZLateS30Outer001RowAssembly (reprice original_001_row_from_repriced_fitted_pair_tiles)
open FranklV22YZLateS30Outer001DirectedAffine (cutoffQ cutoff tailCheck)
open FranklV22YZLateS30Outer001PairTail (tailPairCover tailPairCover_sound)
open FranklV22YZLateS30CachedAxisPlan (checkRect checkRect_sound)
open FranklV22YZLateOuterRowCoefficients (Row rowIntervals)
open FranklV22YZLateS30Row2HighEdgeCells (qCell buildAt highX highY)
open FranklV22YZLateS30Row2LastTwoCompactInterior (lowerY actual_last_two_compact)
open FranklV22YZLateS30Row2LastTwoLabelledBridge (repriced_last_two_has_actual_row)
open FranklV22YZLateS30Row2LastTwoRepricedTail (original_row2_tail_actual)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZLateActualFittedEndpointDispatch (actual_fitted_rate_between)
open FranklV22YZLateS30ActualLabelledOuter (labelledLower)
open FranklV22YZLateS30Outer001FourthRowLastLabelled (accountingRow)
open FranklV22YZLateOuterNumerator (roof)
open FranklV22YZEarlyRawTransfer (sourceT)
open FranklV22YZEarlyTangent (A0)
open FranklV10MaskedConstants (bitEntropy)

open FranklV22YZLateS30Outer001Row2Diagnostic (yAll tailPass tailOnly lowerOnly upperOnly)
open FranklV22YZLateS30Row2AdaptiveUpper (adaptiveUpper)
open FranklV22YZLateS30Row2AdaptiveLower (adaptiveLower)
open FranklV22YZLateS30Row2HighEdgeCells (rectCheck rectCheck_sound)

theorem checked_build_from_tail {i : ℕ} (OK : tailOnly i=true) : ∃ r,buildAt i=some r := by
  unfold tailOnly at OK
  cases HR : buildAt i with
  | none => simp [HR] at OK
  | some r => exact ⟨r,rfl⟩

theorem genuine_first_pair_from_components {i : ℕ} {r : Row}
    (T0 : tailOnly i=true) (L0 : lowerOnly i=true ∨ adaptiveLower i=true)
    (C0 : upperOnly i=true ∨ adaptiveUpper i=true)
    (HR : buildAt i=some r) :
    admissible (reprice r 0.012)=true ∧
    ∀ {q u y w : ℝ}, Holds (qCell i) q → q∈Ioc (0:ℝ) 1 →
      0<u → u≤y → y≤1 → w∈Icc (0:ℝ) 1 → w*A0 u+(1-w)*A0 y=A0 q →
      0<genuinePaidPair (reprice r 0.012) u y w := by
  let c := reprice r 0.012
  have T : tailPass c i=true := by simpa [tailOnly,HR] using T0
  unfold tailPass at T
  obtain ⟨A,T⟩ := Bool.and_eq_true_iff.mp T
  refine ⟨A,?_⟩
  intro q u y w HQ Q0 U UY Y W F
  have U0 : u∈Ioc (0:ℝ) 1 := ⟨U,UY.trans Y⟩
  have Y0 : y∈Ioc (0:ℝ) 1 := ⟨U.trans_le UY,Y⟩
  obtain ⟨Uq,Qy⟩ := actual_fitted_rate_between U0 Y0 Q0 UY W F
  by_cases S : u≤cutoff
  · cases B : rowIntervals c with
    | none => simp [B] at T
    | some b =>
      simp only [B,Bool.and_eq_true] at T
      have YY : Holds (yAll i) y := ⟨HQ.1.trans Qy,by simpa only [yAll,Rat.cast_one] using Y⟩
      have UI : u∈Ioo (0:ℝ) 1 := ⟨U,S.trans_lt (by norm_num [cutoff,cutoffQ])⟩
      simpa only [Rat.cast_zero] using tailPairCover_sound 13 B A T.1 T.2 HQ YY UI S Y0 W F
  · have XX : Holds (highX i) u := ⟨le_of_lt (lt_of_not_ge S),Uq.trans HQ.2⟩
    by_cases CY : (0.99:ℝ)≤y
    · have YY : Holds highY y := ⟨by simpa only [highY,Rat.cast_ofScientific] using CY,
        by simpa only [highY,Rat.cast_one] using Y⟩
      rcases C0 with C0|C0
      · have CU : checkRect c (qCell i) (highX i) highY 0 19=true := by
          simpa [upperOnly,HR] using C0
        simpa only [Rat.cast_zero] using checkRect_sound 19 HQ XX YY U0 Y0 W F CU
      · have CU : rectCheck c (qCell i) (highX i) highY 0 19=true := by
          simpa [adaptiveUpper,HR] using C0
        simpa only [Rat.cast_zero] using rectCheck_sound 19 HQ XX YY U0 Y0 W F CU
    · have YY : Holds (lowerY i) y := ⟨HQ.1.trans Qy,
        by simpa only [lowerY,Rat.cast_ofScientific] using (le_of_lt (lt_of_not_ge CY))⟩
      rcases L0 with L0|L0
      · have CL : checkRect c (qCell i) (highX i) (lowerY i) 0 17=true := by
          simpa [lowerOnly,HR] using L0
        simpa only [Rat.cast_zero] using checkRect_sound 17 HQ XX YY U0 Y0 W F CL
      · have CL : rectCheck c (qCell i) (highX i) (lowerY i) 0 17=true := by
          simpa [adaptiveLower,HR] using L0
        simpa only [Rat.cast_zero] using rectCheck_sound 17 HQ XX YY U0 Y0 W F CL

theorem genuine_last_pair {i : ℕ} {r : Row}
    (I : i∈([14,15]:List ℕ)) (R : buildAt i=some r)
    {q u y w : ℝ} (HQ : Holds (qCell i) q) (Q0 : q∈Ioc (0:ℝ) 1)
    (U : 0<u) (UY : u≤y) (Y : y≤1) (W : w∈Icc (0:ℝ) 1)
    (F : w*A0 u+(1-w)*A0 y=A0 q) :
    0<genuinePaidPair (reprice r 0.012) u y w := by
  have U0 : u∈Ioc (0:ℝ) 1 := ⟨U,UY.trans Y⟩
  have Y0 : y∈Ioc (0:ℝ) 1 := ⟨U.trans_le UY,Y⟩
  by_cases S : cutoff≤u
  · exact (by norm_num : (0:ℝ)≤0.001).trans_lt (actual_last_two_compact I R HQ Q0 U0 Y0 UY S W F)
  · have T : u≤cutoff := le_of_lt (lt_of_not_ge S)
    have Qy := (actual_fitted_rate_between U0 Y0 Q0 UY W F).2
    have UI : u∈Ioo (0:ℝ) 1 := ⟨U,T.trans_lt (by norm_num [cutoff,cutoffQ])⟩
    exact (by norm_num : (0:ℝ)≤0.001).trans_lt (original_row2_tail_actual (r:=r) I R HQ Y0 Qy UI T W F)

theorem row2_legal_fit {i : ℕ} {q : ℝ} (I : i<row2.tiles) (HQ : Holds (qCell i) q) :
    q∈Ioc (0:ℝ) 1 := by
  have X0 : (0:ℝ)≤(i:ℝ) := Nat.cast_nonneg i
  have X1 : (i:ℝ)+1≤16 := by
    have IH : i<16 := I
    exact_mod_cast (Nat.succ_le_of_lt IH)
  have L : (0.85:ℝ)≤q := by
    have L := HQ.1
    norm_num [qCell,tileAt,row2] at L
    linarith only [L,X0]
  have R : q≤(0.856:ℝ) := by
    have R := HQ.2
    norm_num [qCell,tileAt,row2] at R
    linarith only [R,X1]
  exact ⟨(by norm_num : (0:ℝ)<0.85).trans_le L,R.trans (by norm_num)⟩

theorem original_row2_labelled_from_components {C I : Type*} [Fintype C] [Fintype I]
    (tails : ∀ i<14,tailOnly i=true)
    (middles : ∀ i<14,lowerOnly i=true ∨ adaptiveLower i=true)
    (uppers : ∀ i<14,upperOnly i=true ∨ adaptiveUpper i=true)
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
  refine original_001_row_from_repriced_fitted_pair_tiles row2
    (by norm_num [row2]) (by norm_num [row2]) (by norm_num [row2]) (by norm_num [row2,roof])
    ?_ v w z m q score hv0 hv hw0 hw hz hm he
    (by simpa only [row2,Rat.cast_ofScientific] using qBand)
    (by linarith only [mFloor])
    (by simpa only [row2,Rat.cast_ofScientific] using mFloor) entropyFloor ?_
  · intro i I
    by_cases T : i<14
    · have C := tails i T
      obtain ⟨r,HR⟩ := checked_build_from_tail C
      obtain ⟨A,Direct⟩ := genuine_first_pair_from_components C (middles i T) (uppers i T) HR
      refine ⟨r,0.012,HR,A,?_⟩
      intro qr u y w HQ U UY Y W F
      exact Direct HQ (row2_legal_fit I HQ) U UY Y W F
    · have I0 : i<16 := I
      have II : i=14 ∨ i=15 := by omega
      have J : i∈([14,15]:List ℕ) := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using II
      obtain ⟨r,HR,A⟩ := repriced_last_two_has_actual_row i J
      refine ⟨r,0.012,HR,A,?_⟩
      intro qr u y w HQ U UY Y W F
      exact genuine_last_pair J HR HQ (row2_legal_fit I HQ) U UY Y W F
  · intro r i Hr
    have L := (build_fixes_allowance_and_floor Hr).1
    simpa only [labelledLower,accountingRow,L] using account

end FranklV22YZLateS30Outer001Row2AdaptiveComponents
#print axioms FranklV22YZLateS30Outer001Row2AdaptiveComponents.original_row2_labelled_from_components
