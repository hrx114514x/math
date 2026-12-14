import Suite.FKSGroupCapacityCollapse

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E U P G : Type}
  [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
  [DecidableEq U] [Fintype U] [DecidableEq P] [Fintype P] [DecidableEq G]
variable {ed : E→Finset V} {cap : V→ℕ} {x : E→ℝ}

def cloneBlockShapes (cloned : P→Finset U) (group : P→G) (g : G) : Finset (Finset U) :=
  (Finset.univ.filter (fun p => group p=g)).image cloned

theorem cloned_mem_blockShapes (cloned : P→Finset U) (group : P→G) (p : P) :
    cloned p∈cloneBlockShapes cloned group (group p) := by
  exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)

/-- This version allows parallel clone labels and applies directly to
the manuscript's planes on distinct shapes instead of raw labels. -/
theorem CloneRefinement.same_origin_same_shape_under_shape_planes
    (C : CloneRefinement ed cap x U P) (group : P→G) (k : G→ℕ)
    (hdis : ∀ p q,group p≠group q→Disjoint (C.cloned p) (C.cloned q))
    (S : ∀ g,SupportedPlane
      (fun t : cloneBlockShapes C.cloned group g => t.1) (fun _ => 1/(k g:ℝ)))
    (p q : P) (H : C.origin p=C.origin q) :
    group p=group q ∧ C.cloned p=C.cloned q := by
  classical
  have hg : group p=group q := by
    by_contra hh
    exact C.origin_unsplit p q H (hdis p q hh)
  let T := cloneBlockShapes C.cloned group (group p)
  let line (t : T) := t.1
  let Z := usedVertices line
  have ha : C.cloned p∈T := cloned_mem_blockShapes C.cloned group p
  have hb : C.cloned q∈T := by
    change C.cloned q∈cloneBlockShapes C.cloned group (group p)
    rw [hg]
    exact cloned_mem_blockShapes C.cloned group q
  have HI : Set.InjOn C.vertex (Z : Set U) := by
    intro u hu v hv huv
    by_cases hne : u=v
    · exact hne
    · exfalso
      obtain ⟨s,hs,_⟩ := (S (group p)).unique_line u v hu hv hne
      obtain ⟨r,hr,hr'⟩ := Finset.mem_image.mp s.2
      have H' : u∈C.cloned r ∧ v∈C.cloned r := by rwa [hr']
      exact hne (C.vertex_injOn_line r H'.1 H'.2 huv)
  have hp : C.cloned p⊆Z := by
    intro u hu
    exact Finset.mem_biUnion.mpr ⟨(⟨C.cloned p,ha⟩ : T),Finset.mem_univ _,hu⟩
  have hq : C.cloned q⊆Z := by
    intro u hu
    exact Finset.mem_biUnion.mpr ⟨(⟨C.cloned q,hb⟩ : T),Finset.mem_univ _,hu⟩
  have HE : (C.cloned p).image C.vertex=(C.cloned q).image C.vertex := by
    rw [C.origin_proj,C.origin_proj,H]
  refine ⟨hg,?_⟩
  ext u
  constructor
  · intro hu
    have HI' := Finset.mem_image_of_mem C.vertex hu
    rw [HE] at HI'
    obtain ⟨v,hv,hvu⟩ := Finset.mem_image.mp HI'
    simpa only [HI (hq hv) (hp hu) hvu] using hv
  · intro hu
    have HI' := Finset.mem_image_of_mem C.vertex hu
    rw [← HE] at HI'
    obtain ⟨v,hv,hvu⟩ := Finset.mem_image.mp HI'
    simpa only [HI (hp hv) (hq hu) hvu] using hv

theorem CloneRefinement.collapse_plane_shape_pieces
    (C : CloneRefinement ed cap x U P) (group : P→G) (k : G→ℕ)
    (hx : ∀ e,0<x e) (hne : ∀ e,(ed e).Nonempty)
    (hdis : ∀ p q,group p≠group q→Disjoint (C.cloned p) (C.cloned q))
    (S : ∀ g,SupportedPlane
      (fun t : cloneBlockShapes C.cloned group g => t.1) (fun _ => 1/(k g:ℝ))) :
    ∃ D : CloneRefinement ed cap x U E,
      D.vertex=C.vertex ∧ D.origin=id ∧ D.weight=x ∧
      ∀ p,D.cloned (C.origin p)=C.cloned p := by
  apply C.collapse_same_shape hx hne
  intro p q h
  exact (C.same_origin_same_shape_under_shape_planes group k hdis S p q h).2

#print axioms CloneRefinement.collapse_plane_shape_pieces
end
end FKS
