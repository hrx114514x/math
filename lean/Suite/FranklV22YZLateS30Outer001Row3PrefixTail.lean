import Suite.FranklV22YZLateS30Outer001PairTail

namespace FranklV22YZLateS30Outer001Row3PrefixTail
open Set Finset FranklV22YZIntervals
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

def qCell (i : ℕ) : QInterval := tileAt row3 i
def yCell (i : ℕ) : QInterval := ⟨(qCell i).lo,1⟩
def buildCell (i : ℕ) : Option Row := build (qCell i) row3.forced row3.factor row3.fee

def priorTailCheck (i : ℕ) : Bool :=
  match buildCell i with
  | none => false
  | some r =>
    admissible r &&
      match rowIntervals r with
      | none => false
      | some B => tailCheck r B 1.2 0 && tailPairCover r B (qCell i) 1.2 0 0.005 13 (yCell i)

set_option maxRecDepth 22000 in
theorem original_all_twenty_tail_checks : (List.range 20).all priorTailCheck=true := by native_decide

theorem original_prefix_tail_actual {i : ℕ} {r : Row} {x y q w : ℝ}
    (hi : i<20) (Br : buildCell i=some r)
    (HQ : Holds (qCell i) q) (hy : y∈Ioc (0:ℝ) 1) (hQY : q≤y)
    (hx : x∈Ioo (0:ℝ) 1) (hxc : x≤cutoff) (W : w∈Icc (0:ℝ) 1)
    (Fit : w*A0 x+(1-w)*A0 y=A0 q) :
    (0.005:ℝ)<twoAtoms (indepWeight (r.m:ℝ)) sourceΓ (r.m:ℝ) trueK
      (r.tau:ℝ) trueDelta (beta/(r.m:ℝ)) (r.eta:ℝ)
      (offset r.allowance (r.m:ℝ)/(r.m:ℝ)^2) x y w := by
  have H := (List.all_eq_true.mp original_all_twenty_tail_checks) i (List.mem_range.mpr hi)
  unfold priorTailCheck at H
  rw [Br] at H
  obtain ⟨A,B⟩ := Bool.and_eq_true_iff.mp H
  cases U : rowIntervals r with
  | none => simp [U] at B
  | some b =>
    simp only [U,Bool.and_eq_true] at B
    have Y : Holds (yCell i) y := ⟨HQ.1.trans hQY,by simpa only [yCell,Rat.cast_one] using hy.2⟩
    simpa only [Rat.cast_ofScientific] using tailPairCover_sound 13 U A B.1 B.2 HQ Y hx hxc hy W Fit

end FranklV22YZLateS30Outer001Row3PrefixTail
#print axioms FranklV22YZLateS30Outer001Row3PrefixTail.original_prefix_tail_actual
