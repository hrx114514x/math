import Suite.FranklS31ClosedFullTailJoin
namespace FranklS31TailNumerics
open FranklS31Directed FranklS31SevenSingleton

theorem tail_row2_right_witness : compactTail (1:Fin 7) true=true := by native_decide

theorem actual_row2_right_tail_directed {y : ℝ} (hy : y∈Set.Icc (0.8556:ℝ) 0.99) :
    let gap := (tailBranch (1:Fin 7) (.coord 0)).real (tailEnv y)
    (0<gap→(goal 1:ℝ)≤(tailExpr 1 true true (.coord 0)).real (tailEnv y)) ∧
    (gap<0→(goal 1:ℝ)≤(tailExpr 1 true false (.coord 0)).real (tailEnv y)) ∧
    (gap=0→(goal 1:ℝ)≤(tailExpr 1 true true (.coord 0)).real (tailEnv y) ∨
      (goal 1:ℝ)≤(tailExpr 1 true false (.coord 0)).real (tailEnv y)) := by
  apply adaptive_tail_sound 1 true 13 (a:=qRat true) (b:=0.99)
  · norm_num [qRat] at hy ⊢
    exact hy
  · exact tail_row2_right_witness

theorem actual_row2_right_tail_closed {y : ℝ} (hy : y∈Set.Icc (0.8556:ℝ) 1) :
    let gap := (tailBranch (1:Fin 7) (.coord 0)).real (tailEnv y)
    (0<gap→(goal 1:ℝ)≤(tailExpr 1 true true (.coord 0)).real (tailEnv y)) ∧
    (gap<0→(goal 1:ℝ)≤(tailExpr 1 true false (.coord 0)).real (tailEnv y)) ∧
    (gap=0→(goal 1:ℝ)≤(tailExpr 1 true true (.coord 0)).real (tailEnv y) ∨
      (goal 1:ℝ)≤(tailExpr 1 true false (.coord 0)).real (tailEnv y)) := by
  apply FranklS31ClosedHighTail.compact_and_closed_high_tail 1 true tail_row2_right_witness
  norm_num [qRat] at hy ⊢
  exact hy

end FranklS31TailNumerics
#print axioms FranklS31TailNumerics.actual_row2_right_tail_directed

#print axioms FranklS31TailNumerics.actual_row2_right_tail_closed
