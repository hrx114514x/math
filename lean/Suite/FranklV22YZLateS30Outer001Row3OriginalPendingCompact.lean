import Suite.FranklV22YZLateS30Outer001Row3PrefixJoin
import Suite.FranklV22YZLateS30Outer001Row3SuffixConsumer
import Suite.FranklV22YZLateS30Outer001FourthRowLastLabelled

namespace FranklV22YZLateS30Outer001Row3OriginalPendingCompact
open Set Finset FranklV22YZIntervals
open scoped BigOperators
open FranklV22YZLateS30Outer001TileParameters
open FranklV22YZLateS30Outer001Row3PrefixTail
open FranklV22YZLateS30Outer001Row3PrefixJoin
open FranklV22YZLateS30Outer001Row3SuffixConsumer
open FranklV22YZLateS30Outer001RowAssembly (original_001_row_from_any_actual_finite_tile_solver)
open FranklV22YZLateS30Outer001DirectedAffine (cutoff check)
open FranklV22YZLateS30Outer001FourthRowLastLabelled (accountingRow)
open FranklV22YZLateS30ActualLabelledOuter (labelledLower)
open FranklV22YZLateOuterRowCoefficients (Row)
open FranklV22YZLateFirstOuterConfig (trueK trueDelta)
open FranklV22YZLateOuterNumerator (roof beta offset)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZEarlyRawTransfer (sourceT sourceΓ)
open FranklV22YZLateOuterPairBoxes (twoAtoms)
open FranklV22YZEarlyTangent (A0)
open FranklV10MaskedConstants (bitEntropy)

theorem row3_q_legal {i : ℕ} {q : ℝ} (I : i<row3.tiles) (Q : Holds (tileAt row3 i) q) :
    q∈Ioc (0:ℝ) 1 := by
  have I0 : 0 ≤ (i:ℝ) := Nat.cast_nonneg i
  have I1 : (i:ℝ)+1≤34 := by
    have h : i<34 := I
    exact_mod_cast (Nat.succ_le_of_lt h)
  have L : (0.85:ℝ)≤q := by
    have h := Q.1
    norm_num [tileAt,row3] at h
    push_cast at h
    linarith only [h,I0]
  have U : q≤(0.902:ℝ) := by
    have h := Q.2
    norm_num [tileAt,row3] at h
    push_cast at h
    linarith only [h,I1]
  exact ⟨(by norm_num : (0:ℝ)<0.85).trans_le L,U.trans (by norm_num)⟩

theorem original_row3_prefix_has_built_row {i : ℕ} (I : i<20) :
    ∃ r,buildCell i=some r := by
  have T := (List.all_eq_true.mp original_all_twenty_tail_checks) i (List.mem_range.mpr I)
  unfold priorTailCheck at T
  cases H : buildCell i with
  | none => simp [H] at T
  | some r => exact ⟨r,rfl⟩

/-- The labelled original Row 3 follows from exactly the prefix's
remaining compact two-rate condition. The 20 small-rate tails and
the 14 suffix tiles are concrete verified statements, not callbacks. -/
theorem original_row3_labelled_histories_from_compact_prefix
    {C I : Type*} [Fintype C] [Fintype I]
    (remaining : ∀ {i : ℕ} {r : Row} {q x y w : ℝ}, i<20 →
      buildCell i=some r → Holds (qCell i) q →
      cutoff≤x → x≤q → q≤y → y≤1 → w∈Icc (0:ℝ) 1 →
      w*A0 x+(1-w)*A0 y=A0 q →
      0<twoAtoms (indepWeight (r.m:ℝ)) sourceΓ (r.m:ℝ) trueK
        (r.tau:ℝ) trueDelta (beta/(r.m:ℝ)) (r.eta:ℝ)
        (offset r.allowance (r.m:ℝ)/(r.m:ℝ)^2) x y w)
    (v : C→ℝ) (w z : C→I→ℝ) (m q score : ℝ)
    (hv0 : ∀ j,0≤v j) (hv : ∑ j,v j=1)
    (hw0 : ∀ j i,0≤w j i) (hw : ∀ j,∑ i,w j i=1)
    (hz : ∀ j i,z j i∈Icc (0:ℝ) 1)
    (hm : ∑ j,v j*(∑ i,w j i*z j i)=m)
    (he : ∑ j,v j*(∑ i,w j i*bitEntropy (z j i))=m*A0 q)
    (qBand : q∈Icc (0.850:ℝ) 0.902)
    (mFloor : 0.64≤m) (eFloor : (0.295:ℝ)≤m*A0 q)
    (account : labelledLower accountingRow v w z m≤score/sourceT) :
    0<score := by
  refine original_001_row_from_any_actual_finite_tile_solver row3
    (by norm_num [row3]) (by norm_num [row3]) (by norm_num [row3])
    (by norm_num [row3,roof]) ?_ v w z m q score hv0 hv hw0 hw hz hm he
    (by simpa only [row3,Rat.cast_ofScientific] using qBand)
    (by linarith only [mFloor]) (by simpa only [row3,Rat.cast_ofScientific] using mFloor) eFloor ?_
  · intro i it
    by_cases h : i<20
    · obtain ⟨r,R⟩ := original_row3_prefix_has_built_row h
      refine ⟨r,R,exact_prefix_tail_admissible h R,?_⟩
      intro q Q p x P S X F Cap
      apply original_prefix_finite_from_actual_compact h R (row3_q_legal it Q) Q p x P S X F Cap
      exact remaining h R Q
    · have L := le_of_not_gt h
      obtain ⟨r,R,K⟩ := original_row3_suffix_certificate i L it
      have Adm : admissible r=true := by
        unfold check at K
        exact (Bool.and_eq_true_iff.mp K).1
      refine ⟨r,R,Adm,?_⟩
      intro q Q p x P S X F Cap
      exact original_row3_suffix_finite p x L it R Q P S X F Cap
  · intro r i H
    have E := (build_fixes_allowance_and_floor H).1
    simpa only [labelledLower,accountingRow,E] using account

end FranklV22YZLateS30Outer001Row3OriginalPendingCompact
#print axioms FranklV22YZLateS30Outer001Row3OriginalPendingCompact.original_row3_labelled_histories_from_compact_prefix
