import Suite.FranklV22YZLateAllowance136ActualCompact
import Suite.FranklV22YZLateAllowance136TailReal
import Suite.FranklV22YZEarlyDirectedFull

namespace FranklV22YZLateAllowance136TailNative
open Real Set
open FranklV22YZIntervals
open FranklV22YZLateAtomBox (A0Box A0Box_sound A0_antitone_closed)
open FranklV22YZLateOuterRowCoefficients
open FranklV22YZLateAllowance136ActualCompact
open FranklV22YZEarlyDirectedFull (left right box_cases)

def yA : QInterval := ⟨0.85,1⟩
def yB : QInterval := ⟨0.856,1⟩

def tailCell (r : Row) (B : RowI) (coord : ℚ) (Y : QInterval) (target : ℚ) : Bool :=
  match A0Box Y,atomRow r B Y with
  | some A,some f=>decide (target<B.nBase.lo+f+1.4*max 0 (coord-A.hi))
  | _,_=>false

def tailCover (r : Row) (B : RowI) (coord target : ℚ) : ℕ→QInterval→Bool
  | 0,Y=>tailCell r B coord Y target
  | n+1,Y=>tailCell r B coord Y target ||
      (tailCover r B coord target n (left Y) && tailCover r B coord target n (right Y))

def tailPhysical (r : Row) (qh target : ℚ) (n : ℕ) (Y : QInterval) : Bool :=
  match rowIntervals r,A0Box (point qh) with
  | some B,some A=>tailCover r B A.lo target n Y
  | _,_=>false

def firstTwoCoords : Bool :=
  match A0Box (point 0.622),A0Box (point ((0.622:ℚ)^2)) with
  | some A,some B=>decide (A.hi≤1.1 ∧ B.hi≤1.8)
  | _,_=>false

theorem profileA_tail_actual_bool : tailPhysical profileA 0.85225 0.001 11 yA=true := by native_decide
theorem profileB_tail_actual_bool : tailPhysical profileB 0.8595 0.001 11 yB=true := by native_decide
theorem actual_tail_upper_coords_bool : firstTwoCoords=true := by native_decide

end FranklV22YZLateAllowance136TailNative
#print axioms FranklV22YZLateAllowance136TailNative.profileA_tail_actual_bool
#print axioms FranklV22YZLateAllowance136TailNative.profileB_tail_actual_bool
#print axioms FranklV22YZLateAllowance136TailNative.actual_tail_upper_coords_bool
