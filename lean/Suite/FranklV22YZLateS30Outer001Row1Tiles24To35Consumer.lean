import Suite.FranklV22YZLateS30Outer001Row1Tiles24To35
import Suite.FranklV22YZLateS30Outer001PairRowAssembly
import Suite.FranklV22YZLateS30Outer001FourthRowLastLabelled
import Suite.FranklV22YZLateActualFittedEndpointDispatch

namespace FranklV22YZLateS30Outer001Row1Tiles24To35
open Real Set Finset FranklV22YZIntervals
open scoped BigOperators
open FranklV22YZLateOuterRowCoefficients (Row rowIntervals)
open FranklV22YZLateS30Outer001TileParameters
open FranklV22YZLateS30Outer001DirectedAffine (cutoffQ cutoff tailCheck)
open FranklV22YZLateS30Outer001PairTail (tailPairCover tailPairCover_sound)
open FranklV22YZLateS30CachedAxisPlan (checkRect checkRect_sound)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZLateActualFittedEndpointDispatch (actual_fitted_rate_between)
open FranklV22YZLateS30Outer001RowAssembly
open FranklV22YZLateS30Original001LabelledConsumer
open FranklV22YZLateS30ActualLabelledOuter (labelledLower)
open FranklV22YZLateS30Outer001FourthRowLastLabelled (accountingRow)
open FranklV22YZLateOuterNumerator (roof)
open FranklV22YZEarlyRawTransfer (sourceT)
open FranklV22YZEarlyTangent (A0)
open FranklV10MaskedConstants (bitEntropy)
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000

abbrev subDesign : Design := ⟨0.736,0.793,12,row1.factor,row1.fee,row1.forced⟩

theorem tiles_eq (j : ℕ) : tileAt subDesign j = tileAt row1 (24+j) := by
  unfold tileAt subDesign row1
  congr 1 <;> push_cast <;> norm_num <;> ring

theorem tile_cert (BC : batchCheck=true) (j : ℕ) (J : j<12) :
    ∃ (r : Row), build (tileAt row1 (24+j)) row1.forced row1.factor row1.fee=some r ∧
      admissible r=true ∧
      ∀ {q x y w : ℝ}, Holds (tileAt row1 (24+j)) q →
        0<x → x≤y → y≤1 → w∈Icc (0:ℝ) 1 →
        w*A0 x+(1-w)*A0 y=A0 q → 0<genuinePaidPair r x y w := by
  let Q := tileAt row1 (24+j)
  have E := (List.all_eq_true.mp BC) j (List.mem_range.mpr J)
  change candidate (24+j)=true at E
  unfold candidate at E
  change (match build Q row1.forced row1.factor row1.fee with
    | none => false
    | some r =>
      (match rowIntervals r with
       | none => false
       | some B => tailCheck r B 1.2 0.02 && tailPairCover r B Q 1.2 0.02 0 18 ⟨Q.lo,1⟩) &&
      checkRect r Q ⟨cutoffQ,Q.hi⟩ ⟨Q.lo,1⟩ 0 18)=true at E
  cases B : build Q row1.forced row1.factor row1.fee with
  | none => simp [B] at E
  | some r =>
    rw [B] at E
    obtain ⟨T,C⟩ := Bool.and_eq_true_iff.mp E
    have AC : admissible r=true := by
      have A := C
      unfold checkRect at A
      exact (Bool.and_eq_true_iff.mp A).1
    refine ⟨r,rfl,AC,?_⟩
    intro q x y w HQ X XY Y W FIT
    change Holds Q q at HQ
    have J' : (j:ℝ)<12 := by exact_mod_cast J
    have Hq0 : (0:ℝ)<Q.lo := by
      change (0:ℝ)<((tileAt row1 (24+j)).lo:ℝ)
      rw [←tiles_eq]
      norm_num [tileAt,subDesign,Rat.cast_ofScientific,Rat.cast_add,Rat.cast_mul,Rat.cast_div]
      positivity
    have Hq1 : (Q.hi:ℝ)≤1 := by
      change ((tileAt row1 (24+j)).hi:ℝ)≤1
      rw [←tiles_eq]
      norm_num [tileAt,subDesign,Rat.cast_ofScientific,Rat.cast_add,Rat.cast_mul,Rat.cast_div]
      linarith
    have Q0 : q∈Ioc (0:ℝ) 1 := ⟨Hq0.trans_le HQ.1,HQ.2.trans Hq1⟩
    have X0 : x∈Ioc (0:ℝ) 1 := ⟨X,XY.trans Y⟩
    have Y0 : y∈Ioc (0:ℝ) 1 := ⟨X.trans_le XY,Y⟩
    obtain ⟨xq,qy⟩ := actual_fitted_rate_between X0 Y0 Q0 XY W FIT
    have HY : Holds ⟨Q.lo,1⟩ y := ⟨HQ.1.trans qy,by simpa only [Rat.cast_one] using Y⟩
    by_cases CX : (cutoffQ:ℝ)≤x
    · simpa only [Rat.cast_zero] using checkRect_sound 18 (r:=r) (X:=⟨cutoffQ,Q.hi⟩) (Y:=⟨Q.lo,1⟩) (t:=0)
        HQ ⟨CX,xq.trans HQ.2⟩ HY X0 Y0 W FIT C
    · cases BR : rowIntervals r with
      | none => simp [BR] at T
      | some BI =>
        rw [BR] at T
        obtain ⟨TS,TC⟩ := Bool.and_eq_true_iff.mp T
        have XI : x∈Ioo (0:ℝ) 1 :=
          ⟨X,(lt_of_not_ge CX).trans (by norm_num [cutoffQ])⟩
        simpa only [Rat.cast_zero] using tailPairCover_sound 18 BR AC TS TC HQ HY XI
          (show x≤cutoff from (lt_of_not_ge CX).le) Y0 W FIT

theorem original_row1_24_to_35_actual_labelled_from_batch (BC : batchCheck=true) {C I : Type*} [Fintype C] [Fintype I]
    (v : C→ℝ) (w z : C→I→ℝ) (m q score : ℝ)
    (hv0 : ∀ j,0≤v j) (hv : ∑ j,v j=1)
    (hw0 : ∀ j i,0≤w j i) (hw : ∀ j,∑ i,w j i=1)
    (hz : ∀ j i,z j i∈Icc (0:ℝ) 1)
    (hm : ∑ j,v j*(∑ i,w j i*z j i)=m)
    (he : ∑ j,v j*(∑ i,w j i*bitEntropy (z j i))=m*A0 q)
    (Q : q∈Icc (0.736:ℝ) 0.793) (M : (0.622:ℝ)≤m)
    (Ent : (0.295:ℝ)≤m*A0 q)
    (account : labelledLower accountingRow v w z m≤score/sourceT) :
    0<score := by
  have cert (i : ℕ) (Ii : i<subDesign.tiles) :
      ∃ (r : Row), build (tileAt subDesign i) subDesign.forced subDesign.factor subDesign.fee=some r ∧
        admissible r=true ∧
        ∀ {q x y w : ℝ}, Holds (tileAt subDesign i) q →
          0<x → x≤y → y≤1 → w∈Icc (0:ℝ) 1 →
          w*A0 x+(1-w)*A0 y=A0 q → 0<genuinePaidPair r x y w := by
    rw [tiles_eq]
    exact tile_cert BC i Ii
  refine original_001_row_from_actual_fitted_pair_tiles subDesign (by decide) (by norm_num [subDesign])
    (by norm_num [subDesign,Rat.cast_ofScientific]) (by norm_num [subDesign,roof,Rat.cast_ofScientific])
    cert v w z m q score hv0 hv hw0 hw hz hm he
    (by simpa only [subDesign,Rat.cast_ofScientific] using Q)
    ((by norm_num : (0.6112:ℝ)≤0.622).trans M)
    (by simpa only [subDesign,row1,Rat.cast_ofScientific] using M) Ent ?_
  intro r i HR
  have EA := (build_fixes_allowance_and_floor HR).1
  simpa only [labelledLower,accountingRow,EA] using account


theorem original_row1_24_to_35_actual_labelled {C I : Type*} [Fintype C] [Fintype I]
    (v : C→ℝ) (w z : C→I→ℝ) (m q score : ℝ)
    (hv0 : ∀ j,0≤v j) (hv : ∑ j,v j=1)
    (hw0 : ∀ j i,0≤w j i) (hw : ∀ j,∑ i,w j i=1)
    (hz : ∀ j i,z j i∈Icc (0:ℝ) 1)
    (hm : ∑ j,v j*(∑ i,w j i*z j i)=m)
    (he : ∑ j,v j*(∑ i,w j i*bitEntropy (z j i))=m*A0 q)
    (Q : q∈Icc (0.736:ℝ) 0.793) (M : (0.622:ℝ)≤m)
    (Ent : (0.295:ℝ)≤m*A0 q)
    (account : labelledLower accountingRow v w z m≤score/sourceT) :
    0<score :=
  original_row1_24_to_35_actual_labelled_from_batch batch_native v w z m q score
    hv0 hv hw0 hw hz hm he Q M Ent account

end FranklV22YZLateS30Outer001Row1Tiles24To35
#print axioms FranklV22YZLateS30Outer001Row1Tiles24To35.original_row1_24_to_35_actual_labelled_from_batch
#print axioms FranklV22YZLateS30Outer001Row1Tiles24To35.original_row1_24_to_35_actual_labelled
