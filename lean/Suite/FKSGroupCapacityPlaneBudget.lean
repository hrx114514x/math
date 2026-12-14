import Suite.FKSGroupCapacityUnclonePlane
import Suite.FKSGroupCapacityFill

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E U P G : Type}
  [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
  [DecidableEq U] [Fintype U] [DecidableEq P] [Fintype P] [DecidableEq G]
variable {ed : E→Finset V} {cap : V→ℕ} {x : E→ℝ}

theorem CloneRefinement.origin_surjective_on_positive (C : CloneRefinement ed cap x U P)
    (e : E) (hx : 0<x e) : ∃ p,C.origin p=e := by
  classical
  by_contra! H
  have H' : (Finset.univ.filter (fun p : P => C.origin p=e))=∅ := by
    ext p
    simp [H p]
  have Hz := C.weight_sum e
  rw [H',Finset.sum_empty] at Hz
  linarith only [Hz,hx]

/-- Each distinct projected plane touching an original vertex consumes
its own physical clone, so the number of such planes is bounded by
the original integer capacity. -/
theorem CloneRefinement.projected_plane_capacity (C : CloneRefinement ed cap x U P)
    (group : E→G) (hpos : ∀ e,0<x e)
    (hdis : ∀ p q,group (C.origin p)≠group (C.origin q) →
      Disjoint (C.cloned p) (C.cloned q))
    (v : V) :
    ((incidentEdges ed v).image group).card≤cap v := by
  classical
  let T := (incidentEdges ed v).image group
  let Uv := Finset.univ.filter (fun u : U => C.vertex u=v)
  have H (g : T) : ∃ p u, group (C.origin p)=g.1 ∧ u∈C.cloned p ∧ C.vertex u=v := by
    obtain ⟨e,he,hg⟩ := Finset.mem_image.mp g.2
    obtain ⟨p,hp⟩ := C.origin_surjective_on_positive e (hpos e)
    have hv : v∈(C.cloned p).image C.vertex := by
      rw [C.origin_proj,hp]
      exact (Finset.mem_filter.mp he).2
    obtain ⟨u,hu,huv⟩ := Finset.mem_image.mp hv
    exact ⟨p,u,hp ▸ hg,hu,huv⟩
  choose piece slot hp hs hv using H
  let f (g : T) : Uv := ⟨slot g,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv g⟩⟩
  have hf : Function.Injective f := by
    intro g j H
    by_contra Hne
    have hgj : g.1≠j.1 := fun H => Hne (Subtype.ext H)
    have hD := Finset.disjoint_left.mp (hdis (piece g) (piece j)
      (fun Q => hgj ((hp g).symm.trans (Q.trans (hp j)))))
    have HE : slot g=slot j := congrArg Subtype.val H
    exact hD (hs g) (HE.symm ▸ hs j)
  have Hc : T.card≤Uv.card := by simpa using Fintype.card_le_of_injective f hf
  exact Hc.trans (C.cap_slots v)

#print axioms CloneRefinement.projected_plane_capacity
end
end FKS
