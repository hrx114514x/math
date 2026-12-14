import Suite.FKSGroupCapacityProjection
import Suite.FKSEqualityBoundaryPlane

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E U P C₀ : Type}
  [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
  [DecidableEq U] [Fintype U] [DecidableEq P] [Fintype P] [DecidableEq C₀]
variable {ed : E→Finset V} {cap : V→ℕ} {x : E→ℝ}

theorem CloneRefinement.vertex_injOn_line (C : CloneRefinement ed cap x U P) (p : P) :
    Set.InjOn C.vertex ((C.cloned p : Finset U) : Set U) := by
  apply Finset.injOn_of_card_image_eq
  rw [C.origin_proj,C.origin_rank]

/-- The ground projection is injective on every actual clone plane:
if two points shared an original vertex, their unique common line
would violate rank-preservation on that line. -/
theorem CloneRefinement.vertex_injOn_plane (C : CloneRefinement ed cap x U P)
    (label : P→C₀) (c : C₀)
    (S : SupportedPlane (fun p : {p // label p=c} => C.cloned p.1) (fun p => C.weight p.1)) :
    Set.InjOn C.vertex ((usedVertices (fun p : {p // label p=c} => C.cloned p.1) : Finset U) : Set U) := by
  intro u hu v hv H
  by_contra hneq
  obtain ⟨p,Hp,_⟩ := S.unique_line u v hu hv hneq
  exact hneq (C.vertex_injOn_line p.1 Hp.1 Hp.2 H)

/-- An origin cannot split across different clone planes, and within
its own plane every one of its positive clone labels has the same
underlying cloned line. -/
theorem CloneRefinement.same_origin_same_plane_and_line (C : CloneRefinement ed cap x U P)
    (label : P→C₀)
    (hdis : ∀ p q,label p≠label q→Disjoint (C.cloned p) (C.cloned q))
    (S : ∀ c,SupportedPlane (fun p : {p // label p=c} => C.cloned p.1) (fun p => C.weight p.1))
    (p q : P) (H : C.origin p=C.origin q) :
    label p=label q ∧ C.cloned p=C.cloned q := by
  classical
  have hl : label p=label q := by
    by_contra h
    exact C.origin_unsplit p q H (hdis p q h)
  let Z : Finset U := usedVertices (fun r : {r // label r=label p} => C.cloned r.1)
  have hZ : Set.InjOn C.vertex (Z : Set U) := C.vertex_injOn_plane label (label p) (S (label p))
  have hp : C.cloned p⊆Z := by
    intro u hu
    exact Finset.mem_biUnion.mpr ⟨⟨p,rfl⟩,Finset.mem_univ _,hu⟩
  have hq : C.cloned q⊆Z := by
    intro u hu
    exact Finset.mem_biUnion.mpr ⟨⟨q,hl.symm⟩,Finset.mem_univ _,hu⟩
  have HE : (C.cloned p).image C.vertex=(C.cloned q).image C.vertex := by
    rw [C.origin_proj,C.origin_proj,H]
  refine ⟨hl,?_⟩
  ext u
  constructor
  · intro hu
    have HI := Finset.mem_image_of_mem C.vertex hu
    rw [HE] at HI
    obtain ⟨v,hv,hvu⟩ := Finset.mem_image.mp HI
    simpa only [hZ (hq hv) (hp hu) hvu] using hv
  · intro hu
    have HI := Finset.mem_image_of_mem C.vertex hu
    rw [← HE] at HI
    obtain ⟨v,hv,hvu⟩ := Finset.mem_image.mp HI
    simpa only [hZ (hp hv) (hq hu) hvu] using hv

#print axioms CloneRefinement.vertex_injOn_plane
#print axioms CloneRefinement.same_origin_same_plane_and_line
end
end FKS
