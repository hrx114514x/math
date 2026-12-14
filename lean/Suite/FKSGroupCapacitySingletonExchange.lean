import Suite.FKSGroupCapacityScore
import Suite.FKSGroupCapacityDegree

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type}
  [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem capacityMatching_insert_singleton_of_room (ed : E→Finset V) (b : V→ℕ)
    (m : Finset E) (hm : CapacityMatching ed b m)
    (e : E) (he : e∉m) (v : V) (hev : ed e={v})
    (hv : projectedDegree ed m v<b v) :
    CapacityMatching ed b (insert e m) := by
  classical
  intro w
  by_cases H : w=v
  · subst w
    rw [Finset.filter_insert,(if_pos (by simp [hev] : v∈ed e)),
      Finset.card_insert_of_not_mem (fun H => he (Finset.mem_filter.mp H).1)]
    exact hv
  · rw [Finset.filter_insert,if_neg (by simpa [hev] using H)]
    exact hm w

/-- Every positive singleton absent from a score-optimal selection
already sees its point filled. If plane choices can avoid that point,
this criterion depends only on the number of selected singleton labels. -/
theorem optimal_capacity_singleton_selected_or_full (ed : E→Finset V) (b : V→ℕ)
    (price : E→ℝ) (M : ℝ)
    (hsup : ∀ m,CapacityMatching ed b m→capacityPrice price m≤M)
    (m : Finset E) (hm : CapacityMatching ed b m) (hopt : capacityPrice price m=M)
    (e : E) (v : V) (hev : ed e={v}) (he : 0<price e) :
    e∈m ∨ projectedDegree ed m v=b v := by
  classical
  by_cases H : e∈m
  · exact Or.inl H
  right
  apply le_antisymm (hm v)
  by_contra! Hroom
  have Hcap := capacityMatching_insert_singleton_of_room ed b m hm e H v hev Hroom
  have Hprice := hsup _ Hcap
  change (∑ f∈insert e m,price f)≤M at Hprice
  rw [Finset.sum_insert H] at Hprice
  change (∑ f∈m,price f)=M at hopt
  linarith only [Hprice,hopt,he]

theorem optimal_capacity_all_singletons_when_plane_choices_avoid
    (ed : E→Finset V) (b : V→ℕ) (price : E→ℝ) (M : ℝ)
    (hsup : ∀ m,CapacityMatching ed b m→capacityPrice price m≤M)
    (singletons free : Finset E) (v : V)
    (hm : CapacityMatching ed b (singletons∪free))
    (hopt : capacityPrice price (singletons∪free)=M)
    (havoids : ∀ e∈free,v∉ed e)
    (hroom : projectedDegree ed singletons v<b v) :
    ∀ e,ed e={v}→0<price e→e∈singletons := by
  classical
  intro e hev hpos
  have Hdeg : projectedDegree ed (singletons∪free) v=projectedDegree ed singletons v := by
    unfold projectedDegree
    congr 1
    ext d
    simp only [Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro ⟨h | h,hv⟩
      · exact ⟨h,hv⟩
      · exact (havoids d h hv).elim
    · exact fun ⟨h,hv⟩ => ⟨Or.inl h,hv⟩
  rcases optimal_capacity_singleton_selected_or_full ed b price M hsup _ hm hopt e v hev hpos with H|H
  · exact (Finset.mem_union.mp H).resolve_right (fun he => havoids e he (by simp [hev]))
  · rw [Hdeg] at H
    omega

#print axioms optimal_capacity_singleton_selected_or_full
#print axioms optimal_capacity_all_singletons_when_plane_choices_avoid
end
end FKS
