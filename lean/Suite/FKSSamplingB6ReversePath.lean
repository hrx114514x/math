import Suite.FKSSamplingB6EndpointContext

namespace FKS
open SimpleGraph
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
noncomputable section
variable {V E : Type} [DecidableEq V]

theorem actual_six_path_reversal {W : Type*} (G : SimpleGraph W)
    (ed : E → Finset V) (lift : W → V) (w : Fin 7 → W) (old : Fin 6 → E)
    (p : G.Walk (w 0) (w 6)) (hp : p.IsPath)
    (hOld : ∀ i : Fin 6,ed (old i)={lift (w i.castSucc),lift (w i.succ)})
    (hArc : ∀ i : Fin 6,s(w i.castSucc,w i.succ)∈p.edges) :
    let w' (i : Fin 7) := w i.rev
    let e' (i : Fin 6) := old i.rev
    ∃ q : G.Walk (w' 0) (w' 6), q.IsPath ∧
      ∀ i : Fin 6,ed (e' i)={lift (w' i.castSucc),lift (w' i.succ)} ∧
        s(w' i.castSucc,w' i.succ)∈q.edges := by
  intro w' e'
  have start : w' 0=w 6 := rfl
  have stop : w' 6=w 0 := rfl
  let q : G.Walk (w' 0) (w' 6) := p.reverse
  refine ⟨q,hp.reverse,?_⟩
  intro i
  have hE := hOld i.rev
  have hP := hArc i.rev
  change ed (old i.rev)={lift (w i.castSucc.rev),lift (w i.succ.rev)} ∧
    s(w i.castSucc.rev,w i.succ.rev)∈p.reverse.edges
  rw [Fin.rev_castSucc,Fin.rev_succ,Walk.edges_reverse,List.mem_reverse,Sym2.eq_swap]
  exact ⟨hE.trans (Finset.pair_comm _ _),hP⟩

theorem actual_six_path_orientation_rule {W : Type*} {G : SimpleGraph W}
    (w : Fin 7 → W) (f r : ℝ) :
    (G.IsBridge s(w 0,w 1)∨(¬G.IsBridge s(w 5,w 6)∧r ≤ f)) ∨
    (G.IsBridge s(w 5,w 6)∨(¬G.IsBridge s(w 0,w 1)∧f ≤ r)) := by
  by_cases H₀ : G.IsBridge s(w 0,w 1)
  · exact Or.inl (Or.inl H₀)
  by_cases H₆ : G.IsBridge s(w 5,w 6)
  · exact Or.inr (Or.inl H₆)
  rcases le_total r f with H|H
  · exact Or.inl (Or.inr ⟨H₆,H⟩)
  · exact Or.inr (Or.inr ⟨H₀,H⟩)

#print axioms actual_six_path_reversal
#print axioms actual_six_path_orientation_rule
end
end FKS
