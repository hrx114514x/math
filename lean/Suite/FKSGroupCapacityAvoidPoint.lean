import Suite.FKSGroupCapacityPlaneLines
import Suite.FKSEqualityPlaneGroups
import Suite.FKSGroupCapacityActualPlaneBlocks

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem saturated_plane_group_avoids_vertex_of_member
    (ed : E→Finset V) (x w : E→ℝ) (S : Finset E)
    (H : IsSaturatedPlaneGroup ed x w S) (e : E) (he : e∈S) (v : V) :
    ∃ f∈S,v∉ed f ∧ w f=w e := by
  classical
  obtain ⟨k,⟨P,_⟩,_,_,Hflat⟩ := H
  obtain ⟨t,ht⟩ := P.has_avoiding_line v
  obtain ⟨f,hf,Hf⟩ := Finset.mem_image.mp t.2
  exact ⟨f,hf,fun H => ht (Hf ▸ H),Hflat f hf e he⟩

/-- When the positive support decomposes into isolated plane blocks, a
price-optimal unit matching can be chosen to avoid any one ground point.
Parallel labels cause no difficulty. -/
theorem price_optimal_matching_avoids_plane_point
    (ed : E→Finset V) (x w : E→ℝ) (m : Finset E) (hm : Matching ed m)
    (hS : ∀ e,∃ S,e∈S ∧ IsSaturatedPlaneGroup ed x w S) (v : V) :
    ∃ n,Matching ed n ∧ (∀ f∈n,v∉ed f) ∧ matchingScore w n=matchingScore w m := by
  classical
  by_cases H : ∃ e∈m,v∈ed e
  · obtain ⟨e,he,hev⟩ := H
    obtain ⟨S,heS,HS⟩ := hS e
    obtain ⟨f,hfS,hfv,hw⟩ := saturated_plane_group_avoids_vertex_of_member ed x w S HS e heS v
    have heq : intersectingCloneBlock ed e=S :=
      saturated_plane_eq_intersecting_block ed x w S HS e heS
    have Hout (u : E) (hu : u∈m.erase e) : u∉S := by
      have H := Finset.mem_erase.mp hu
      have Hdis := hm e he u H.2 H.1.symm
      rw [← heq]
      exact fun h => (Finset.mem_filter.mp h).2 Hdis
    have HF : f∉m.erase e := fun h => Hout _ h hfS
    have hIso : ∀ b∈m.erase e,Disjoint (ed f) (ed b) :=
      fun b hb => HS.choose_spec.2.2.1 f hfS b (Hout b hb)
    let n := insert f (m.erase e)
    refine ⟨n,?_,?_,?_⟩
    · intro a ha b hb hab
      change a∈insert f (m.erase e) at ha
      change b∈insert f (m.erase e) at hb
      rcases Finset.mem_insert.mp ha with HA|HA
      · subst a
        rcases Finset.mem_insert.mp hb with HB|HB
        · exact (hab HB.symm).elim
        · exact hIso _ HB
      · rcases Finset.mem_insert.mp hb with HB|HB
        · subst b
          exact (hIso _ HA).symm
        · exact hm _ (Finset.mem_erase.mp HA).2 _ (Finset.mem_erase.mp HB).2 hab
    · intro a ha hv
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact hfv hv
      · have H := Finset.mem_erase.mp ha
        exact (Finset.disjoint_left.mp (hm e he a H.2 H.1.symm)) hev hv
    · unfold n matchingScore
      rw [Finset.sum_insert HF,hw,add_comm,Finset.sum_erase_add _ _ he]
  · refine ⟨m,hm,?_,rfl⟩
    exact fun e he hv => H ⟨e,he,hv⟩

#print axioms price_optimal_matching_avoids_plane_point
end
end FKS
