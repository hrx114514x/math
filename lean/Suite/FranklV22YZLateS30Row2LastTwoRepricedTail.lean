import Suite.FranklV22YZLateS30Outer001PairTail
import Suite.FranklV22YZLateS30Outer001RepricedRowAssembly

namespace FranklV22YZLateS30Row2LastTwoRepricedTail
open Set Finset FranklV22YZIntervals
open FranklV22YZLateS30Outer001RowAssembly (reprice)
open FranklV22YZLateS30Outer001TileParameters
open FranklV22YZLateS30Outer001DirectedAffine (cutoff tailCheck)
open FranklV22YZLateS30Outer001PairTail (tailPairCover tailPairCover_sound)
open FranklV22YZLateOuterRowCoefficients (Row rowIntervals)
open FranklV22YZLateFirstOuterConfig (trueK trueDelta)
open FranklV22YZLateOuterNumerator (beta offset)
open FranklV22YZLateOuterFittedScore (indepWeight)
open FranklV22YZEarlyRawTransfer (sourceΓ)
open FranklV22YZLateOuterPairBoxes (twoAtoms)
open FranklV22YZEarlyTangent (A0)

def qCell (i : ℕ) : QInterval := tileAt row2 i
def yCell (i : ℕ) : QInterval := ⟨(qCell i).lo,1⟩
def buildCell (i : ℕ) : Option Row := build (qCell i) row2.forced row2.factor row2.fee

def row2TailCheck (i : ℕ) : Bool :=
  match buildCell i with
  | none => false
  | some r =>
    let r := reprice r 0.012
    admissible r &&
      match rowIntervals r with
      | none => false
      | some B => tailCheck r B 1.2 0 && tailPairCover r B (qCell i) 1.2 0 0.001 13 (yCell i)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem exact_last_two_repriced_tail_checks : ([14,15]:List ℕ).all row2TailCheck=true := by native_decide

theorem original_row2_tail_actual {i : ℕ} {r : Row} {x y q w : ℝ}
    (hi : i∈([14,15]:List ℕ)) (Br : buildCell i=some r)
    (HQ : Holds (qCell i) q) (hy : y∈Ioc (0:ℝ) 1) (hQY : q≤y)
    (hx : x∈Ioo (0:ℝ) 1) (hxc : x≤cutoff) (W : w∈Icc (0:ℝ) 1)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.001:ℝ)<twoAtoms (indepWeight (r.m:ℝ)) sourceΓ (r.m:ℝ) trueK
      (r.tau:ℝ) trueDelta (beta/(r.m:ℝ)) ((reprice r 0.012).eta:ℝ)
      (offset r.allowance (r.m:ℝ)/(r.m:ℝ)^2) x y w := by
  have H := (List.all_eq_true.mp exact_last_two_repriced_tail_checks) i hi
  unfold row2TailCheck at H
  rw [Br] at H
  obtain ⟨A,B⟩ := Bool.and_eq_true_iff.mp H
  cases U : rowIntervals (reprice r 0.012) with
  | none => simp [U] at B
  | some b =>
    simp only [U,Bool.and_eq_true] at B
    have Y : Holds (yCell i) y := ⟨HQ.1.trans hQY,by simpa only [yCell,Rat.cast_one] using hy.2⟩
    simpa only [Rat.cast_ofScientific,reprice] using tailPairCover_sound 13 U A B.1 B.2 HQ Y hx hxc hy W Fit

end FranklV22YZLateS30Row2LastTwoRepricedTail
#print axioms FranklV22YZLateS30Row2LastTwoRepricedTail.original_row2_tail_actual
