import Suite.FranklV22YZLateAllowance136ActualCompact
import Suite.FranklV22YZLateAllowance136HighEdgeNumerics
import Suite.FranklV22YZLateAllowance136OriginalSingletons
import Suite.FranklV22YZEarlyDirectedFull

namespace FranklV22YZLateAllowance136HighEndpointCover
open Real Set
open FranklV22YZIntervals
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateAllowance136ActualCompact
open FranklV22YZLateAllowance136HighEdgeNumerics (smallRateCore)
open FranklV22YZLateAllowance136OriginalSingletons (qBandA qBandB)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZLateOuterNumerator (beta offset)
open FranklV22YZLateOuterPairBoxes (twoAtoms)
open FranklV22YZLateFirstOuterConfig (trueK trueDelta)
open FranklV22YZEarlyRawTransfer (sourceΓ)
open FranklV22YZEarlyTangent (A0)
open FranklV22YZEarlyDirectedFull (left right box_cases)

def endpointCheck (r : Row) (B : RowI) (Q X : QInterval) (margin : ℚ) : Bool :=
  match pairRowAt r B Q X (point 1) with
  | some l=>decide (margin<l)
  | none=>false

def endpointCover (r : Row) (B : RowI) (Q : QInterval) (margin : ℚ) : ℕ→QInterval→Bool
  | 0,X=>endpointCheck r B Q X margin
  | n+1,X=>endpointCheck r B Q X margin ||
      (endpointCover r B Q margin n (left X) && endpointCover r B Q margin n (right X))

def endpointBand (r : Row) (Q X : QInterval) (margin : ℚ) (n : ℕ) : Bool :=
  match rowIntervals r with
  | some B=>endpointCover r B Q margin n X
  | none=>false

noncomputable def scoreAtOne (r : Row) (x w : ℝ) : ℝ :=
  twoAtoms (indepWeight (r.m:ℝ)) sourceΓ (r.m:ℝ) trueK
    (r.tau:ℝ) trueDelta (beta/(r.m:ℝ)) (r.eta:ℝ)
    (offset r.allowance (r.m:ℝ)/(r.m:ℝ)^2) x 1 w

set_option maxRecDepth 12000 in
theorem endpointCheck_sound {r : Row} {B : RowI} {Q X : QInterval} {margin : ℚ} {q x w : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (A0' : 0 ≤ indepWeight (r.m:ℝ))
    (I : rowIntervals r=some B) (HQ : Holds Q q) (HX : Holds X x)
    (X0 : x∈Ioc (0:ℝ) 1) (W : w∈Icc (0:ℝ) 1)
    (E : w*A0 x+(1-w)*A0 1=A0 q) (H : endpointCheck r B Q X margin=true) :
    (margin:ℝ)<scoreAtOne r x w := by
  have Z : rowCellPositive r Q X (point 1) margin=true := by
    have U : pairRow r Q X (point 1)=pairRowAt r B Q X (point 1) := by
      unfold pairRow
      rw [I] <;> rfl
    unfold rowCellPositive
    rw [U]
    unfold endpointCheck at H
    cases J : pairRowAt r B Q X (point 1) <;> simpa only [J] using H
  have Y : Holds (point 1) (1:ℝ) := by simpa only [Rat.cast_one] using point_ok 1
  exact paid_actual_from_checked_cell M A0' HQ HX Y X0 ⟨zero_lt_one,le_rfl⟩ W E Z

theorem endpointCover_sound (n : ℕ) {r : Row} {B : RowI} {Q X : QInterval} {margin : ℚ} {q x w : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (A0' : 0 ≤ indepWeight (r.m:ℝ))
    (I : rowIntervals r=some B) (HQ : Holds Q q) (HX : Holds X x)
    (X0 : x∈Ioc (0:ℝ) 1) (W : w∈Icc (0:ℝ) 1)
    (E : w*A0 x+(1-w)*A0 1=A0 q) (H : endpointCover r B Q margin n X=true) :
    (margin:ℝ)<scoreAtOne r x w := by
  induction n generalizing X with
  | zero=>exact endpointCheck_sound M A0' I HQ HX X0 W E H
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp H with L|R
    · exact endpointCheck_sound M A0' I HQ HX X0 W E L
    · obtain ⟨T,U⟩ := Bool.and_eq_true_iff.mp R
      rcases box_cases HX with P|P
      · exact ih P T
      · exact ih P U

theorem endpointBand_sound (n : ℕ) {r : Row} {Q X : QInterval} {margin : ℚ} {q x w : ℝ}
    (M : (r.m:ℝ)∈Ioo 0 1) (A0' : 0 ≤ indepWeight (r.m:ℝ))
    (HQ : Holds Q q) (HX : Holds X x)
    (X0 : x∈Ioc (0:ℝ) 1) (W : w∈Icc (0:ℝ) 1)
    (E : w*A0 x+(1-w)*A0 1=A0 q) (H : endpointBand r Q X margin n=true) :
    (margin:ℝ)<scoreAtOne r x w := by
  unfold endpointBand at H
  split at H
  · next B I=>exact endpointCover_sound n M A0' I HQ HX X0 W E H
  · contradiction

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem original_profileA_entire_high_edge_endpoint_numeric :
    endpointBand profileA qBandA smallRateCore 0.00005 14=true := by native_decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem original_profileB_entire_high_edge_endpoint_numeric :
    endpointBand profileB qBandB smallRateCore 0.0001 14=true := by native_decide

end FranklV22YZLateAllowance136HighEndpointCover
#print axioms FranklV22YZLateAllowance136HighEndpointCover.endpointBand_sound
#print axioms FranklV22YZLateAllowance136HighEndpointCover.original_profileA_entire_high_edge_endpoint_numeric
#print axioms FranklV22YZLateAllowance136HighEndpointCover.original_profileB_entire_high_edge_endpoint_numeric
