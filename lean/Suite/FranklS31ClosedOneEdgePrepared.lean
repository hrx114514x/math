import Suite.FranklS31ActualClosedOneEdgeWide
import Suite.FranklS31PreparedConstants

namespace FranklS31ClosedOneEdgePrepared
open Set FranklS31Directed FranklS31TailNumerics
open FranklS31SevenSingleton (goal)
open FranklS31ActualSmallTail FranklS31ActualCompactEndpointAssembly
open FranklS31ActualClosedOneEdge (env edgeExpr checkBranchOne)
open FranklS31ActualClosedOneEdgeWide (checkExpr checkCell checkEdge checkEdge_sound mid)
open FranklS31PreparedConstants (Prepared prepare prepared_eval_exact)

def preparedExpr (p : Prepared) (target a b : ℚ) : Bool :=
  let out := p.eval (env a b)
  out.1 && decide (target≤out.2.lo)

def preparedCell (bf cf ct : Prepared) (target a b : ℚ) : Bool :=
  let R := bf.eval (env a b)
  if R.1 && decide (0≤R.2.lo) then preparedExpr ct target a b
  else if R.1 && decide (R.2.hi<0) then preparedExpr cf target a b
  else preparedExpr ct target a b && preparedExpr cf target a b

def preparedCover (bf cf ct : Prepared) (target : ℚ) (a b : ℚ) : Nat→Bool
  | 0 => preparedCell bf cf ct target a b
  | n+1 => if preparedCell bf cf ct target a b then true else
    preparedCover bf cf ct target a (mid a b) n && preparedCover bf cf ct target (mid a b) b n

def preparedEdge (j : Fin 7) (right : Bool) (a b : ℚ) (n : ℕ) : Bool :=
  let bf := prepare (tailBranch j (.coord 0))
  let cf := prepare (edgeExpr j right false)
  let ct := prepare (edgeExpr j right true)
  preparedCover bf cf ct (goal j) a b n

theorem prepared_cell_exact (j : Fin 7) (right : Bool) (a b : ℚ) :
    preparedCell (prepare (tailBranch j (.coord 0))) (prepare (edgeExpr j right false))
      (prepare (edgeExpr j right true)) (goal j) a b=checkCell j right a b := by
  simp only [preparedCell,preparedExpr,prepared_eval_exact,checkCell,checkExpr]

theorem prepared_edge_exact (j : Fin 7) (right : Bool) (a b : ℚ) (n : ℕ) :
    preparedEdge j right a b n=checkEdge j right a b n := by
  induction n generalizing a b with
  | zero => exact prepared_cell_exact j right a b
  | succ n ih =>
    have U := ih a (mid a b)
    have V := ih (mid a b) b
    unfold preparedEdge at U V
    unfold preparedEdge
    simp only [preparedCover,checkEdge,prepared_cell_exact,U,V]

theorem prepared_edge_sound (j : Fin 7) (right : Bool) (n : ℕ) {a b : ℚ} {x : ℝ}
    (X : x∈Icc (a:ℝ) b) (hy : checkBranchOne j=true) (ok : preparedEdge j right a b n=true) :
    -loss j≤actualPair j (qRat right:ℝ) x 1-debit j := by
  rw [prepared_edge_exact] at ok
  exact checkEdge_sound j right n X hy ok

end FranklS31ClosedOneEdgePrepared
#print axioms FranklS31ClosedOneEdgePrepared.prepared_edge_sound
