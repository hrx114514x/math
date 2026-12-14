import Suite.FKSGroupCapacitySparseFiber

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
variable {ed : E→Finset V} {cap : V→ℕ} {x : E→ℝ}

/-- Actual rank-preserving refinement with a bound linear in the total
number of allowed incidence-slot pairs. This bounds the number of
positive clone labels, not the runtime of finding the law. -/
theorem AnchoredAllocation.sparse_clone_refinement (A : AnchoredAllocation ed cap x)
    (hx : ∀ e,0<x e) :
    ∃ (P : Type) (_ : Fintype P) (_ : DecidableEq P),
      Fintype.card P≤∑ e,((∑ v : ↥(ed e),(A.allowed e v.1).card)+1) ∧
      ∃ C : CloneRefinement ed cap x (CapacityClone cap) P,
        (∀ p,0<C.weight p) ∧ C.vertex=Sigma.fst := by
  classical
  have HH := fun e => A.sparse_piece_fiber e (hx e)
  choose J hJ slot weight hcard hpos hsum hmarg using HH
  letI (e : E) : Fintype (J e) := hJ e
  letI (e : E) : DecidableEq (J e) := Classical.decEq _
  let P := Sigma J
  let raw (p : P) : A.Piece := ⟨p.1,slot p.1 p.2⟩
  let cloned (p : P) := A.cloned (raw p)
  let wt (p : P) := weight p.1 p.2
  have hS (e : E) (v : V) (j : Fin (cap v)) :
      (∑ t : J e,if (⟨v,j⟩ : CapacityClone cap)∈cloned ⟨e,t⟩ then wt ⟨e,t⟩ else 0) =
        if v∈ed e ∧ j∈A.allowed e v then A.mass e v j else 0 := by
    by_cases hv : v∈ed e
    · by_cases hj : j∈A.allowed e v
      · rw [if_pos ⟨hv,hj⟩]
        change (∑ t : J e,if (⟨v,j⟩ : CapacityClone cap)∈A.cloned ⟨e,slot e t⟩ then weight e t else 0)=_
        simp_rw [A.mem_cloned_iff e _ v j hv hj]
        exact hmarg e ⟨v,hv⟩ ⟨j,hj⟩
      · rw [if_neg (fun H => hj H.2)]
        apply Finset.sum_eq_zero
        intro t _
        apply if_neg
        intro H
        obtain ⟨w,_,Hw⟩ := Finset.mem_image.mp H
        have HW : w=⟨v,hv⟩ := Subtype.ext (congrArg Sigma.fst Hw)
        subst w
        have Hj : (slot e t ⟨v,hv⟩).1=j := eq_of_heq (Sigma.mk.inj_iff.mp Hw).2
        exact hj (Hj ▸ (slot e t ⟨v,hv⟩).2)
    · rw [if_neg (fun H => hv H.1)]
      apply Finset.sum_eq_zero
      intro t _
      apply if_neg
      intro H
      obtain ⟨w,_,Hw⟩ := Finset.mem_image.mp H
      have Hwv : w.1=v := congrArg Sigma.fst Hw
      exact hv (Hwv ▸ w.2)
  let C : CloneRefinement ed cap x (CapacityClone cap) P := {
    vertex := Sigma.fst
    origin := Sigma.fst
    cloned := cloned
    weight := wt
    cap_slots := fun v => (capacityClone_slots cap v).le
    origin_proj := fun p => A.cloned_proj (raw p)
    origin_rank := fun p => A.cloned_rank (raw p)
    origin_unsplit := fun p q H =>
      (A.buildRefinement fun e => (hx e).le).origin_unsplit (raw p) (raw q) H
    weight_feasible := by
      refine ⟨fun p => (hpos p.1 p.2).le,?_⟩
      intro u
      obtain ⟨v,j⟩ := u
      rw [Finset.sum_filter,Fintype.sum_sigma]
      simp_rw [hS]
      have HL := A.slot_load v j
      rw [Finset.sum_filter] at HL
      convert HL using 1
      apply Finset.sum_congr rfl
      intro e _
      by_cases H : v∈ed e <;> simp [H]
    weight_sum := by
      intro e
      rw [Finset.sum_filter,Fintype.sum_sigma]
      have H (g : E) : (∑ t : J g,if g=e then wt ⟨g,t⟩ else 0) =
          if g=e then x g else 0 := by
        by_cases H : g=e
        · simpa [H,wt] using hsum g
        · simp [H]
      simp_rw [H]
      simp
  }
  have HC : Fintype.card P≤∑ e,((∑ v : ↥(ed e),(A.allowed e v.1).card)+1) := by
    change Fintype.card (Sigma J)≤_
    rw [Fintype.card_sigma]
    exact Finset.sum_le_sum (fun e _ => hcard e)
  exact ⟨P,inferInstance,inferInstance,HC,C,fun p => hpos p.1 p.2,rfl⟩

#print axioms AnchoredAllocation.sparse_clone_refinement
end
end FKS
