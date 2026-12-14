import Suite.FranklS31ClosedHighTail

namespace FranklS31ClosedHighTail
open Set FranklS31Directed FranklS31SevenSingleton FranklS31TailNumerics

/-- The original upper endpoint no longer requires an interval certificate
for bare log at zero. Any verified truncated witness can be joined to the
unconditional seven-row certificate on the genuine closed upper tail. -/
theorem compact_and_closed_high_tail (j : Fin 7) (right : Bool)
    (h : compactTail j right=true) {y : ℝ} (hy : y∈Icc (qRat right:ℝ) 1) :
    let gap := (tailBranch j (.coord 0)).real (tailEnv y)
    (0<gap→(goal j:ℝ)≤(tailExpr j right true (.coord 0)).real (tailEnv y)) ∧
    (gap<0→(goal j:ℝ)≤(tailExpr j right false (.coord 0)).real (tailEnv y)) ∧
    (gap=0→(goal j:ℝ)≤(tailExpr j right true (.coord 0)).real (tailEnv y) ∨
      (goal j:ℝ)≤(tailExpr j right false (.coord 0)).real (tailEnv y)) := by
  by_cases H : y≤(0.99:ℝ)
  · apply adaptive_tail_sound j right 13 (a:=qRat right) (b:=0.99)
    · refine ⟨hy.1,?_⟩
      exact_mod_cast H
    · exact h
  · obtain ⟨hn,hf⟩ := all_seven_actual_closed_high_tail j right ⟨(lt_of_not_ge H).le,hy.2⟩
    exact ⟨fun he=>(not_lt_of_gt hn he).elim,fun _=>hf,fun he=>(hn.ne he).elim⟩

theorem actual_row1_right_tail_closed {y : ℝ} (hy : y∈Icc (0.8556:ℝ) 1) :
    let gap := (tailBranch (0:Fin 7) (.coord 0)).real (tailEnv y)
    (0<gap→(goal 0:ℝ)≤(tailExpr 0 true true (.coord 0)).real (tailEnv y)) ∧
    (gap<0→(goal 0:ℝ)≤(tailExpr 0 true false (.coord 0)).real (tailEnv y)) ∧
    (gap=0→(goal 0:ℝ)≤(tailExpr 0 true true (.coord 0)).real (tailEnv y) ∨
      (goal 0:ℝ)≤(tailExpr 0 true false (.coord 0)).real (tailEnv y)) := by
  apply compact_and_closed_high_tail 0 true tail_row1_right_witness
  norm_num [qRat] at hy ⊢
  exact hy

end FranklS31ClosedHighTail
#print axioms FranklS31ClosedHighTail.actual_row1_right_tail_closed
