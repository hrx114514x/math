import Suite.FranklS31ClosedFullTailJoin
namespace FranklS31TailNumerics
open FranklS31Directed FranklS31SevenSingleton

theorem tail_row3_left_witness : compactTail (2:Fin 7) false=true := by native_decide

theorem actual_row3_left_tail_directed {y : ℝ} (hy : y∈Set.Icc (0.85248:ℝ) 0.99) :
    let gap := (tailBranch (2:Fin 7) (.coord 0)).real (tailEnv y)
    (0<gap→(goal 2:ℝ)≤(tailExpr 2 false true (.coord 0)).real (tailEnv y)) ∧
    (gap<0→(goal 2:ℝ)≤(tailExpr 2 false false (.coord 0)).real (tailEnv y)) ∧
    (gap=0→(goal 2:ℝ)≤(tailExpr 2 false true (.coord 0)).real (tailEnv y) ∨
      (goal 2:ℝ)≤(tailExpr 2 false false (.coord 0)).real (tailEnv y)) := by
  apply adaptive_tail_sound 2 false 13 (a:=qRat false) (b:=0.99)
  · norm_num [qRat] at hy ⊢
    exact hy
  · exact tail_row3_left_witness

theorem actual_row3_left_tail_closed {y : ℝ} (hy : y∈Set.Icc (0.85248:ℝ) 1) :
    let gap := (tailBranch (2:Fin 7) (.coord 0)).real (tailEnv y)
    (0<gap→(goal 2:ℝ)≤(tailExpr 2 false true (.coord 0)).real (tailEnv y)) ∧
    (gap<0→(goal 2:ℝ)≤(tailExpr 2 false false (.coord 0)).real (tailEnv y)) ∧
    (gap=0→(goal 2:ℝ)≤(tailExpr 2 false true (.coord 0)).real (tailEnv y) ∨
      (goal 2:ℝ)≤(tailExpr 2 false false (.coord 0)).real (tailEnv y)) := by
  apply FranklS31ClosedHighTail.compact_and_closed_high_tail 2 false tail_row3_left_witness
  norm_num [qRat] at hy ⊢
  exact hy

end FranklS31TailNumerics
#print axioms FranklS31TailNumerics.actual_row3_left_tail_directed

#print axioms FranklS31TailNumerics.actual_row3_left_tail_closed
