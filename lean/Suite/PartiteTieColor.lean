import Suite.PartiteTieClasses

namespace LeanSuite.PartiteVectorMoment
open FKS

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

private noncomputable def meetingPoint (pivot edge : Finset V) (h : ¬ Disjoint pivot edge) :
    {v // v ∈ pivot} :=
  ⟨Classical.choose (Finset.not_disjoint_iff.mp h),
    (Classical.choose_spec (Finset.not_disjoint_iff.mp h)).1⟩

private theorem meetingPoint_mem (pivot edge : Finset V) (h : ¬ Disjoint pivot edge) :
    (meetingPoint pivot edge h).1 ∈ edge :=
  (Classical.choose_spec (Finset.not_disjoint_iff.mp h)).2

/-- A common pivot hit gives an exact clique coloring by its vertices.
Empty color classes are allowed, as in the randomized retention step. -/
theorem common_pivot_coloring (edges : E → Finset V) (ties : Finset E)
    (pivot : Finset V) (meet : ∀ e ∈ ties, ¬ Disjoint pivot (edges e)) :
    ∃ color : {e // e ∈ ties} → {v // v ∈ pivot},
      ∀ a b, color a = color b → ¬ Disjoint (edges a.1) (edges b.1) := by
  let color (a : {e // e ∈ ties}) := meetingPoint pivot (edges a.1) (meet a.1 a.2)
  refine ⟨color, fun a b eq hd => ?_⟩
  have ha : (color a).1 ∈ edges a.1 := meetingPoint_mem _ _ _
  have hb : (color b).1 ∈ edges b.1 := meetingPoint_mem _ _ _
  rw [← eq] at hb
  exact Finset.disjoint_left.mp hd ha hb

/-- One option color for ties avoiding a chosen tie, plus one color per
point of that tie. This is exactly the alternative r+1 color bound. -/
theorem chosen_tie_coloring (edges : E → Finset V) (h : E → ℝ)
    (s ties : Finset E) (f r : E) (hr : r ∈ ties)
    (hedge : ∀ e, (edges e).Nonempty) (hh : ∀ e, 0 ≤ h e) (hfpos : 0 < h f)
    (hs : MaximalWeight edges h s)
    (hb : ∀ e ∈ ties, f ∈ blockers edges s e)
    (ht : ∀ e ∈ ties, 2*loss edges s h e = h f) :
    ∃ color : {e // e ∈ ties} → Option {v // v ∈ edges r},
      ∀ a b, color a = color b → ¬ Disjoint (edges a.1) (edges b.1) := by
  classical
  let color (e : {e // e ∈ ties}) : Option {v // v ∈ edges r} :=
    if q : Disjoint (edges r) (edges e.1) then none else
      some (meetingPoint (edges r) (edges e.1) q)
  refine ⟨color, ?_⟩
  intro a b heq
  by_cases ha : Disjoint (edges r) (edges a.1)
  · by_cases hc : Disjoint (edges r) (edges b.1)
    · have sub : ({r,a.1,b.1} : Finset E) ⊆ ties := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact hr
        · exact a.2
        · exact b.2
      exact ties_avoiding_tie_meet edges h s f r a.1 b.1 hedge hh hfpos hs
        (fun e he => hb e (sub he)) (fun e he => ht e (sub he)) ha hc
    · simp [color, ha, hc] at heq
  · by_cases hc : Disjoint (edges r) (edges b.1)
    · simp [color, ha, hc] at heq
    · have he : meetingPoint (edges r) (edges a.1) ha =
          meetingPoint (edges r) (edges b.1) hc := by simpa [color,ha,hc] using heq
      have hma := meetingPoint_mem (edges r) (edges a.1) ha
      have hmb := meetingPoint_mem (edges r) (edges b.1) hc
      rw [← he] at hmb
      exact fun hd => Finset.disjoint_left.mp hd hma hmb

#print axioms common_pivot_coloring
#print axioms chosen_tie_coloring
end LeanSuite.PartiteVectorMoment
