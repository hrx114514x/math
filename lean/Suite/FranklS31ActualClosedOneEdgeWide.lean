import Suite.FranklS31ActualClosedOneEdgeBranches
import Suite.FranklS31IntervalWide

namespace FranklS31ActualClosedOneEdgeWide
open Set
open FranklS31Directed FranklS31TailNumerics
open FranklS31SevenSingleton (goal)
open FranklS31ActualSmallTail FranklS31ActualCompactEndpointAssembly
open FranklS31OriginalDebitDifference
open FranklS31ActualClosedOneEdge (env edgeExpr edgeExpr_value checkBranchOne checkBranchOne_sound)
def checkExpr (j : Fin 7) (right free : Bool) (a b : ℚ) : Bool :=
  let out := (edgeExpr j right free).intervalWide (env a b)
  out.1 && decide (goal j≤out.2.lo)

def checkCell (j : Fin 7) (right : Bool) (a b : ℚ) : Bool :=
  let branch := (tailBranch j (.coord 0)).intervalWide (env a b)
  if branch.1 && decide (0≤branch.2.lo) then checkExpr j right true a b
  else if branch.1 && decide (branch.2.hi<0) then checkExpr j right false a b
  else checkExpr j right true a b && checkExpr j right false a b

def mid (a b : ℚ) := (a+b)/2

def checkEdge (j : Fin 7) (right : Bool) (a b : ℚ) : Nat→Bool
  | 0 => checkCell j right a b
  | n+1 => if checkCell j right a b then true else
    checkEdge j right a (mid a b) n && checkEdge j right (mid a b) b n

private theorem env_sound (a b : ℚ) {x : ℝ} (X : x∈Icc (a:ℝ) b) :
    ∀ i,(env a b i).Holds (tailEnv x i) := by
  intro i
  cases i
  · exact X
  · simpa only [env,tailEnv,Rat.cast_zero] using holds_point (0:ℚ)

theorem checkCell_sound (j : Fin 7) (right : Bool) {a b : ℚ} {x : ℝ}
    (X : x∈Icc (a:ℝ) b) (hy : branchR j 1<0)
    (ok : checkCell j right a b=true) : (goal j:ℝ)≤actualPair j (qRat right:ℝ) x 1 := by
  let B := (tailBranch j (.coord 0)).intervalWide (env a b)
  have transfer (free : Bool) (S : siteR j free x=actualSite j x)
      (H : checkExpr j right free a b=true) : (goal j:ℝ)≤actualPair j (qRat right:ℝ) x 1 := by
    simp only [checkExpr,Bool.and_eq_true,decide_eq_true_eq] at H
    have T := (interval_wide_sound (edgeExpr j right free) _ _ (env_sound a b X) H.1).1
    rw [edgeExpr_value j right free x S hy] at T
    exact (Rat.cast_le.mpr H.2).trans T
  change (if B.1 && decide (0≤B.2.lo) then checkExpr j right true a b
    else if B.1 && decide (B.2.hi<0) then checkExpr j right false a b
    else checkExpr j right true a b && checkExpr j right false a b)=true at ok
  split at ok
  · rename_i H
    simp only [Bool.and_eq_true,decide_eq_true_eq] at H
    have D : 0≤branchR j x :=
      (Rat.cast_nonneg.mpr H.2).trans (interval_wide_sound _ _ _ (env_sound a b X) H.1).1
    exact transfer true (by simp [actualSite,D]) ok
  · split at ok
    · rename_i H
      simp only [Bool.and_eq_true,decide_eq_true_eq] at H
      have D : branchR j x<0 :=
        (interval_wide_sound _ _ _ (env_sound a b X) H.1).2.trans_lt (Rat.cast_lt_zero.mpr H.2)
      exact transfer false (by simp [actualSite,not_le.mpr D]) ok
    · simp only [Bool.and_eq_true] at ok
      by_cases D : 0≤branchR j x
      · exact transfer true (by simp [actualSite,D]) ok.1
      · exact transfer false (by simp [actualSite,D]) ok.2

theorem checkEdge_sound (j : Fin 7) (right : Bool) (n : ℕ) {a b : ℚ} {x : ℝ}
    (X : x∈Icc (a:ℝ) b) (hy : checkBranchOne j=true) (ok : checkEdge j right a b n=true) :
    -loss j≤actualPair j (qRat right:ℝ) x 1-debit j := by
  have aux : (goal j:ℝ)≤actualPair j (qRat right:ℝ) x 1 := by
    induction n generalizing a b with
    | zero => exact checkCell_sound j right X (checkBranchOne_sound j hy) ok
    | succ n ih =>
      by_cases H : checkCell j right a b=true
      · exact checkCell_sound j right X (checkBranchOne_sound j hy) H
      · simp only [checkEdge,if_neg H,Bool.and_eq_true] at ok
        rcases le_total x (mid a b:ℝ) with L|R
        · exact ih ⟨X.1,L⟩ ok.1
        · exact ih ⟨R,X.2⟩ ok.2
  unfold goal at aux
  rw [Rat.cast_sub] at aux
  have D := exact_seven_debit_upper j
  unfold loss debit
  linarith only [aux,D]

end FranklS31ActualClosedOneEdgeWide
#print axioms FranklS31ActualClosedOneEdgeWide.checkEdge_sound
