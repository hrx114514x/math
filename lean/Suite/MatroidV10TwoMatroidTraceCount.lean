import Suite.MatroidV10RigidityRowDeficit

namespace MatroidBounds
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
variable {E D : Type} [Fintype E] [Fintype D] [DecidableEq E]

/-- Two nonempty disjoint-row families with ≥2 live coordinates per row
    cannot jointly separate any nonempty live support. If equality occurs
    in the dimension bound, both families cover every live coordinate,
    creating the extra color-sum dependency. -/
theorem two_colors_no_fractional_trace
    (row : D → Finset E) (color : D → Bool)
    (hMin : ∀ j, 2≤(row j).card)
    (hDis : ∀ i j, color i=color j → i≠j → Disjoint (row i) (row j))
    (hTrace : Function.Injective (traceLinear row)) :
    Fintype.card E=0 := by
  classical
  let T (c : Bool) := Finset.univ.filter (fun i => color i=c)
  let U (c : Bool) := (T c).biUnion row
  have hFam (c : Bool) : Set.PairwiseDisjoint (↑(T c) : Set D) row := by
    intro i hi j hj hn
    exact hDis i j ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm) hn
  have hCount (c : Bool) : (U c).card=∑ j ∈ T c,(row j).card :=
    Finset.card_biUnion (hFam c)
  have hTot : (U false).card+(U true).card = ∑ j : D,(row j).card := by
    rw [hCount,hCount,← Finset.sum_fiberwise Finset.univ color (fun j => (row j).card)]
    simp [T,add_comm]
  have hLower : 2*Fintype.card D≤∑ j : D,(row j).card := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset D)) (fun j _ => hMin j)
    simpa [nsmul_eq_mul,Nat.mul_comm] using h
  have hDim : Fintype.card E≤Fintype.card D := by
    simpa using LinearMap.finrank_le_finrank_of_injective hTrace
  have hU0 := Finset.card_le_univ (U false)
  have hU1 := Finset.card_le_univ (U true)
  have hEq (c : Bool) : U c=Finset.univ := by
    apply Finset.eq_univ_of_card
    cases c <;> omega
  have hEQ : Fintype.card E=Fintype.card D := by omega
  by_cases h0 : Fintype.card E=0
  · exact h0
  · have hNon (c : Bool) : (T c).Nonempty := by
      obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0<(Finset.univ : Finset E).card by simp;omega)
      have he' : e∈U c := by rw [hEq]; exact he
      obtain ⟨j,hj,_⟩ := Finset.mem_biUnion.mp he'
      exact ⟨j,hj⟩
    have hL (c : Bool) (x : E → ℝ) :
        (∑ j ∈ T c,rankLoad x (row j)) = ∑ e : E,x e := by
      unfold rankLoad
      rw [← Finset.sum_biUnion (hFam c)]
      change (∑ e ∈ U c,x e)=_
      rw [hEq]
    have hh := tight_row_dimension_with_complete_colors row color Finset.univ Finset.univ
      (fun c _ => hNon c) (fun c _ x => hL c x) (by
        intro x y hxy
        apply hTrace
        funext j
        exact congrFun hxy ⟨j,Finset.mem_univ j⟩)
    simp at hh
    omega

#print axioms two_colors_no_fractional_trace
end
end MatroidBounds
