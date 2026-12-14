import Suite.FranklV22YZLateS30Outer001Row1Tiles7To23
import Suite.FranklV22YZLateS30Outer001HybridRowAssembly
import Suite.FranklV22YZLateS30Outer001Row1InitialSeven

namespace FranklV22YZLateS30Outer001Row1Cells7To23Consumer
open Set Finset FranklV22YZIntervals
open scoped BigOperators
open FranklV22YZLateS30Outer001Row1Tiles7To23
open FranklV22YZLateS30Outer001TileParameters
open FranklV22YZLateOuterRowCoefficients (Row rowIntervals)
open FranklV22YZLateS30Outer001DirectedAffine (cutoffQ cutoff tailCheck)
open FranklV22YZLateS30Outer001PairTail (tailPairCover tailPairCover_sound)
open FranklV22YZLateS30CachedAxisPlan (checkRect checkRect_sound)
open FranklV22YZLateActualFittedEndpointDispatch (actual_fitted_rate_between)
open FranklV22YZLateS30Outer001RowAssembly
  (actual_fitted_pairs_imply_positive_normalized_001_tile original_001_row_from_any_actual_finite_tile_solver actual_tile_left_in_original_band)
open FranklV22YZLateS30FinitePaidMean (actualNormalizedFormula)
open FranklV22YZLateS30ActualLabelledOuter (labelledLower)
open FranklV22YZLateS30Outer001FourthRowLastLabelled (accountingRow)
open FranklV22YZLateS30Outer001Row1InitialSeven (original_row1_initial_seven_actual_labelled_histories)
open FranklV22YZLateFastHybridCompactCover (genuinePaidPair)
open FranklV22YZLateOuterNumerator (roof)
open FranklV22YZEarlyRawTransfer (sourceT)
open FranklV22YZEarlyTangent (A0)
open FranklV10MaskedConstants (bitEntropy)

theorem row1_tiles7to23_checked_at {i : ℕ} (HL : 7 ≤ i) (HU : i<24) : checks i=true := by
  have L : i-7∈List.range 17 := List.mem_range.mpr (by omega)
  have M : checks (7+(i-7))=true :=
    List.all_eq_true.mp original_row1_tiles7to23_tail_and_compact (i-7) L
  have E : 7+(i-7)=i := by omega
  rwa [E] at M

theorem checked_row_exists {i : ℕ} (H : checks i=true) : ∃ r, buildCell i=some r := by
  unfold checks at H
  cases Hr : buildCell i with
  | none => simp [Hr] at H
  | some r => exact ⟨r,rfl⟩

theorem checked_admissible {i : ℕ} {r : Row} (H : checks i=true) (R : buildCell i=some r) :
    admissible r=true := by
  unfold checks at H
  rw [R] at H
  exact (Bool.and_eq_true_iff.mp H).1

theorem checked_pairs {i : ℕ} {r : Row} {q u v w : ℝ}
    (HC : checks i=true) (R : buildCell i=some r)
    (Q0 : q∈Ioc (0:ℝ) 1) (HQ : Holds (qCell i) q)
    (U : 0<u) (UV : u≤v) (V : v≤1) (W : w∈Icc (0:ℝ) 1)
    (FIT : w*A0 u+(1-w)*A0 v=A0 q) : 0<genuinePaidPair r u v w := by
  have U0 : u∈Ioc (0:ℝ) 1 := ⟨U,UV.trans V⟩
  have V0 : v∈Ioc (0:ℝ) 1 := ⟨U.trans_le UV,V⟩
  obtain ⟨uq,qv⟩ := actual_fitted_rate_between U0 V0 Q0 UV W FIT
  have Y : Holds (yCell i) v := ⟨HQ.1.trans qv,by simpa only [yCell,Rat.cast_one] using V⟩
  have AC := checked_admissible HC R
  unfold checks at HC
  rw [R] at HC
  have H := (Bool.and_eq_true_iff.mp HC).2
  cases B : rowIntervals r with
  | none => simp [B] at H
  | some b =>
    simp only [B,Bool.and_eq_true] at H
    have HT : tailCheck r b 1.2 0.02=true := by tauto
    have HCt : tailPairCover r b (qCell i) 1.2 0.02 0.001 13 (yCell i)=true := by tauto
    have HCc : checkRect r (qCell i) (xCell i) (yCell i) 0.001 12=true := by tauto
    by_cases S : u≤cutoff
    · have C1 : cutoff<1 := by norm_num [cutoff,cutoffQ]
      exact (by norm_num : (0:ℝ)<((0.001:ℚ):ℝ)).trans
        (tailPairCover_sound 13 B AC HT HCt HQ Y ⟨U,S.trans_lt C1⟩ S V0 W FIT)
    · have X : Holds (xCell i) u := ⟨le_of_lt (lt_of_not_ge S),uq.trans HQ.2⟩
      exact (by norm_num : (0:ℝ)<((0.001:ℚ):ℝ)).trans
        (checkRect_sound 12 HQ X Y U0 V0 W FIT HCc)

theorem exact_middle_finite {J : Type*} [Fintype J] {i : ℕ} {r : Row} {q : ℝ}
    (HC : checks i=true) (R : buildCell i=some r)
    (Q0 : q∈Ioc (0:ℝ) 1) (HQ : Holds (qCell i) q) (p x : J→ℝ)
    (P : ∀ j,0≤p j) (S : ∑ j,p j=1) (X : ∀ j,x j∈Ioc (0:ℝ) 1)
    (FIT : ∑ j,p j*A0 (x j)=A0 q) (CAP : (r.m:ℝ)*(∑ j,p j*(x j)⁻¹)≤1) :
    0<actualNormalizedFormula r p x q (r.m:ℝ) := by
  exact actual_fitted_pairs_imply_positive_normalized_001_tile r p x q
    (checked_admissible HC R) P S X FIT CAP
    (fun U UV V W F=>checked_pairs HC R Q0 HQ U UV V W F)

/-- This internal sub-design is exactly the closed union of original
Row1 tiles 7 through 23, and does not choose new roots or a different floor. -/
def slice : Design := ⟨0.65525,0.736,17,row1.factor,row1.fee,row1.forced⟩

theorem slice_tile_eq (j : ℕ) : tileAt slice j=qCell (7+j) := by
  unfold qCell tileAt
  congr 1 <;> norm_num [slice,row1,Nat.cast_add] <;> ring

theorem exact_middle_original_labelled {C I : Type*} [Fintype C] [Fintype I]
    (v : C→ℝ) (w z : C→I→ℝ) (m q score : ℝ)
    (hv0 : ∀ j,0≤v j) (hv : ∑ j,v j=1)
    (hw0 : ∀ j i,0≤w j i) (hw : ∀ j,∑ i,w j i=1)
    (hz : ∀ j i,z j i∈Icc (0:ℝ) 1)
    (hm : ∑ j,v j*(∑ i,w j i*z j i)=m)
    (he : ∑ j,v j*(∑ i,w j i*bitEntropy (z j i))=m*A0 q)
    (Q : q∈Icc (0.65525:ℝ) 0.736) (Mm : 0.622≤m) (E : (0.295:ℝ)≤m*A0 q)
    (account : labelledLower accountingRow v w z m≤score/sourceT) :
    0<score := by
  have M0 : 0.6112≤m := by linarith only [Mm]
  have MF : (slice.forced:ℝ)≤m := by simpa [slice,row1,Rat.cast_ofScientific] using Mm
  have Qs : q∈Icc (slice.lo:ℝ) (slice.hi:ℝ) := by
    simpa only [slice,Rat.cast_ofScientific] using Q
  refine original_001_row_from_any_actual_finite_tile_solver slice
    (by norm_num [slice]) (by norm_num [slice]) (by norm_num [slice]) (by norm_num [slice,roof])
    ?tiles v w z m q score hv0 hv hw0 hw hz hm he Qs M0 MF E ?acct
  case tiles =>
    intro j J
    have J0 : j<17 := J
    have HC := row1_tiles7to23_checked_at (i:=7+j) (by omega) (by omega)
    obtain ⟨r,H⟩ := checked_row_exists HC
    have R : build (tileAt slice j) slice.forced slice.factor slice.fee=some r := by
      rw [slice_tile_eq]
      exact H
    refine ⟨r,R,checked_admissible HC H,?_⟩
    intro qr HQ p x P S X F CAP
    have LP := actual_tile_left_in_original_band slice (by norm_num [slice])
      (by norm_num [slice]) J
    have HP : qr∈Ioc (0:ℝ) 1 := by
      have YC : ((tileAt slice j).hi:ℝ)≤(slice.hi:ℝ) := by
        have JR : (j:ℝ)+1≤17 := by exact_mod_cast (show j+1≤17 by omega)
        norm_num [tileAt,slice,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,
          Rat.cast_ofScientific]
        linarith only [JR]
      exact ⟨(by norm_num [slice] : (0:ℝ)<(slice.lo:ℝ)).trans_le (LP.1.trans HQ.1),
        HQ.2.trans (YC.trans (by norm_num [slice]))⟩
    rw [slice_tile_eq] at HQ
    exact exact_middle_finite HC H HP HQ p x P S X F CAP
  case acct =>
    intro r j R
    obtain ⟨Ea,_,_⟩ := build_fixes_allowance_and_floor R
    simpa only [labelledLower,accountingRow,Ea] using account

theorem original_row1_initial_24_actual_labelled {C I : Type*} [Fintype C] [Fintype I]
    (v : C→ℝ) (w z : C→I→ℝ) (m q score : ℝ)
    (hv0 : ∀ j,0≤v j) (hv : ∑ j,v j=1)
    (hw0 : ∀ j i,0≤w j i) (hw : ∀ j,∑ i,w j i=1)
    (hz : ∀ j i,z j i∈Icc (0:ℝ) 1)
    (hm : ∑ j,v j*(∑ i,w j i*z j i)=m)
    (he : ∑ j,v j*(∑ i,w j i*bitEntropy (z j i))=m*A0 q)
    (Q : q∈Icc (0.622:ℝ) 0.736) (Mm : 0.622≤m) (E : (0.295:ℝ)≤m*A0 q)
    (account : labelledLower accountingRow v w z m≤score/sourceT) :
    0<score := by
  by_cases S : q≤0.65525
  · exact original_row1_initial_seven_actual_labelled_histories v w z m q score
      hv0 hv hw0 hw hz hm he ⟨Q.1,S⟩ Mm E account
  · exact exact_middle_original_labelled v w z m q score
      hv0 hv hw0 hw hz hm he ⟨(lt_of_not_ge S).le,Q.2⟩ Mm E account

end FranklV22YZLateS30Outer001Row1Cells7To23Consumer
#print axioms FranklV22YZLateS30Outer001Row1Cells7To23Consumer.exact_middle_finite
#print axioms FranklV22YZLateS30Outer001Row1Cells7To23Consumer.original_row1_initial_24_actual_labelled
