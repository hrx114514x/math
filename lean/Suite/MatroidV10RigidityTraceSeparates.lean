import Suite.MatroidV10RigidityTrace

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E D : Type} [Fintype E] [Fintype D] [DecidableEq E]

/-- Injective traces separate labels, including when two labels happen to
    share many projected slots across distinct feasible realizations. -/
theorem injective_traces_separate_labels
    (block : D → Finset E) (hInj : Function.Injective (traceLinear block))
    (e f : E) (hSame : ∀ d, e∈block d ↔ f∈block d) : e=f := by
  classical
  let a (u : E) : ℝ := if u=e then 1 else 0
  let b (u : E) : ℝ := if u=f then 1 else 0
  have hOut : traceLinear block a = traceLinear block b := by
    funext d
    change (∑ u ∈ block d,a u) = ∑ u ∈ block d,b u
    simp only [a,b,Finset.sum_ite_eq']
    by_cases h : e∈block d
    · simp [h,(hSame d).mp h]
    · have hF : f∉block d := fun hf => h ((hSame d).mpr hf)
      simp [h,hF]
  have hb := congrFun (hInj hOut) e
  by_cases hn : e=f
  · exact hn
  · 
    simp [a,b,hn] at hb

#print axioms injective_traces_separate_labels
end
end MatroidBounds
