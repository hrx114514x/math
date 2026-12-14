import Suite.FranklS31TailNumerics
import Suite.FranklS31ClosedFullTailJoin
namespace FranklS31TailNumerics
open FranklS31Directed FranklS31SevenSingleton

theorem tail_row1_left_witness : compactTail (0:Fin 7) false=true := by native_decide

theorem actual_row1_left_tail_directed {y : ℝ} (hy : y∈Set.Icc (0.85248:ℝ) 0.99) :
    let gap := (tailBranch (0:Fin 7) (.coord 0)).real (tailEnv y)
    (0<gap→(goal 0:ℝ)≤(tailExpr 0 false true (.coord 0)).real (tailEnv y)) ∧
    (gap<0→(goal 0:ℝ)≤(tailExpr 0 false false (.coord 0)).real (tailEnv y)) ∧
    (gap=0→(goal 0:ℝ)≤(tailExpr 0 false true (.coord 0)).real (tailEnv y) ∨
      (goal 0:ℝ)≤(tailExpr 0 false false (.coord 0)).real (tailEnv y)) := by
  apply adaptive_tail_sound 0 false 13 (a:=qRat false) (b:=0.99)
  · norm_num [qRat] at hy ⊢
    exact hy
  · exact tail_row1_left_witness

end FranklS31TailNumerics
#print axioms FranklS31TailNumerics.actual_row1_left_tail_directed

namespace FranklS31ClosedHighTail
open Set FranklS31Directed FranklS31SevenSingleton FranklS31TailNumerics

theorem actual_row1_left_tail_closed {y : ℝ} (hy : y∈Icc (0.85248:ℝ) 1) :
    let gap := (tailBranch (0:Fin 7) (.coord 0)).real (tailEnv y)
    (0<gap→(goal 0:ℝ)≤(tailExpr 0 false true (.coord 0)).real (tailEnv y)) ∧
    (gap<0→(goal 0:ℝ)≤(tailExpr 0 false false (.coord 0)).real (tailEnv y)) ∧
    (gap=0→(goal 0:ℝ)≤(tailExpr 0 false true (.coord 0)).real (tailEnv y) ∨
      (goal 0:ℝ)≤(tailExpr 0 false false (.coord 0)).real (tailEnv y)) := by
  apply compact_and_closed_high_tail 0 false tail_row1_left_witness
  norm_num [qRat] at hy ⊢
  exact hy

#print axioms actual_row1_left_tail_closed
end FranklS31ClosedHighTail
