import Suite.FKSGroupCapacityDegree
import Suite.FKSGroupCapacityFill

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem matching_degree_le_one (ed : E→Finset V) (m : Finset E)
    (hm : Matching ed m) (v : V) : projectedDegree ed m v≤1 := by
  classical
  by_contra! H
  obtain ⟨e,he,f,hf,hef⟩ := Finset.one_lt_card.mp H
  obtain ⟨hem,hev⟩ := Finset.mem_filter.mp he
  obtain ⟨hfm,hfv⟩ := Finset.mem_filter.mp hf
  exact (Finset.disjoint_left.mp (hm e hem f hfm hef)) hev hfv

theorem capacity_matching_of_unit_matching (ed : E→Finset V) (b : V→ℕ)
    (hB : ∀ e v,v∈ed e→b v=1) (m : Finset E) (hm : Matching ed m) :
    CapacityMatching ed b m := by
  classical
  intro v
  by_cases h : (m.filter (fun e => v∈ed e)).Nonempty
  · obtain ⟨e,he⟩ := h
    rw [hB e v (Finset.mem_filter.mp he).2]
    exact matching_degree_le_one ed m hm v
  · have H := Finset.not_nonempty_iff_eq_empty.mp h
    simp [H]

theorem capacity_feasible_to_unit (ed : E→Finset V) (b : V→ℕ)
    (hB : ∀ e v,v∈ed e→b v=1) (x : E→ℝ) (hx : CapacityFeasible ed b x) :
    Feasible ed x := by
  classical
  refine ⟨fun e => (hx.1 e).1,fun v => ?_⟩
  have H := hx.2 v
  by_cases h : (incidentEdges ed v).Nonempty
  · obtain ⟨e,he⟩ := h
    rw [hB e v (Finset.mem_filter.mp he).2,Nat.cast_one] at H
    exact H
  · have H := Finset.not_nonempty_iff_eq_empty.mp h
    change (∑ e∈incidentEdges ed v,x e)≤_
    simp [H]

#print axioms capacity_matching_of_unit_matching
#print axioms capacity_feasible_to_unit
end
end FKS
