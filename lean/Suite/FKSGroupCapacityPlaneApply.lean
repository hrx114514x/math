import Suite.FKSGroupCapacityPlaneLines
import Suite.FKSGroupCapacityPlaneExtra

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E U P G : Type}
  [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
  [DecidableEq U] [Fintype U] [DecidableEq P] [Fintype P] [DecidableEq G] [Fintype G]
variable {ed : E→Finset V} {cap : V→ℕ} {x : E→ℝ}

theorem CloneRefinement.projected_plane_avoids
    (C : CloneRefinement ed cap x U P) (group : E→G) (g : G) (v : V)
    (v₀ : U)
    (S : SupportedPlane (fun p : {p // group (C.origin p)=g} => C.cloned p.1)
      (fun p => C.weight p.1)) :
    ∃ e,group e=g ∧ v∉ed e := by
  classical
  let P' := {p // group (C.origin p)=g}
  let line (p : P') := C.cloned p.1
  let Z := usedVertices line
  have HI : Set.InjOn C.vertex (Z : Set U) := C.vertex_injOn_plane _ _ S
  by_cases H : ∃ u∈Z,C.vertex u=v
  · obtain ⟨u,hu,huv⟩ := H
    obtain ⟨p,hp⟩ := S.has_avoiding_line u
    refine ⟨C.origin p.1,p.2,?_⟩
    intro hev
    have HE : v∈(C.cloned p.1).image C.vertex := by simpa [C.origin_proj] using hev
    obtain ⟨u',hu',hu'v⟩ := Finset.mem_image.mp HE
    have HZ : u'∈Z := Finset.mem_biUnion.mpr ⟨p,Finset.mem_univ _,hu'⟩
    exact hp (HI HZ hu (hu'v.trans huv.symm) ▸ hu')
  · obtain ⟨p,hp⟩ := S.has_avoiding_line v₀
    refine ⟨C.origin p.1,p.2,?_⟩
    intro hev
    have HE : v∈(C.cloned p.1).image C.vertex := by simpa [C.origin_proj] using hev
    obtain ⟨u,hu,huv⟩ := Finset.mem_image.mp HE
    exact H ⟨u,Finset.mem_biUnion.mpr ⟨p,Finset.mem_univ _,hu⟩,huv⟩

/-- Actual projected plane lines, with the intersection retained
exactly on the specified original vertex. -/
theorem CloneRefinement.projected_plane_two_lines
    (C : CloneRefinement ed cap x U P) (group : E→G)
    (hInj : Function.Injective C.origin) (p₀ : P) (v : V) (hv : v∈ed (C.origin p₀))
    (S : SupportedPlane (fun p : {p // group (C.origin p)=group (C.origin p₀)} => C.cloned p.1)
      (fun p => C.weight p.1)) :
    ∃ a d,group a=group (C.origin p₀) ∧ group d=group (C.origin p₀) ∧ a≠d ∧
      (v∈ed a ∧ v∈ed d) ∧ ∀ w,w∈ed a→w∈ed d→w=v := by
  classical
  let P' := {p // group (C.origin p)=group (C.origin p₀)}
  let line (p : P') := C.cloned p.1
  let Z := usedVertices line
  have HI : Set.InjOn C.vertex (Z : Set U) := C.vertex_injOn_plane _ _ S
  have HE : v∈(C.cloned p₀).image C.vertex := by simpa [C.origin_proj] using hv
  obtain ⟨u,hu,huv⟩ := Finset.mem_image.mp HE
  have HZ : u∈Z := Finset.mem_biUnion.mpr ⟨(⟨p₀,rfl⟩ : P'),Finset.mem_univ _,hu⟩
  obtain ⟨a,d,had,ha,hd,hI⟩ := S.two_lines_at_point u HZ
  have ha' : v∈ed (C.origin a.1) := by
    rw [← C.origin_proj]
    exact Finset.mem_image.mpr ⟨u,ha,huv⟩
  have hd' : v∈ed (C.origin d.1) := by
    rw [← C.origin_proj]
    exact Finset.mem_image.mpr ⟨u,hd,huv⟩
  refine ⟨C.origin a.1,C.origin d.1,a.2,d.2,fun h => had (Subtype.ext (hInj h)),⟨ha',hd'⟩,?_⟩
  intro w hwa hwd
  rw [← C.origin_proj] at hwa hwd
  obtain ⟨z,hza,hzw⟩ := Finset.mem_image.mp hwa
  obtain ⟨z',hz'd,hz'w⟩ := Finset.mem_image.mp hwd
  have hZ₁ : z∈Z := Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hza⟩
  have hZ₂ : z'∈Z := Finset.mem_biUnion.mpr ⟨d,Finset.mem_univ _,hz'd⟩
  have HEZ := HI hZ₁ hZ₂ (hzw.trans hz'w.symm)
  have hzu := hI z hza (HEZ.symm ▸ hz'd)
  calc
    w = C.vertex z := hzw.symm
    _ = C.vertex u := congrArg C.vertex hzu
    _ = v := huv

theorem CloneRefinement.projected_planes_force_unit_capacities
    (C : CloneRefinement ed cap x U P) (group : E→G) (price : E→ℝ) (M : ℝ)
    (hx : ∀ e,0<x e) (hprice : ∀ e,0<price e)
    (hBound : ∀ m,CapacityMatching ed cap m→capacityPrice price m≤M)
    (hSelect : ∀ sel : G→E,(∀ g,group (sel g)=g)→
      capacityPrice price ((Finset.univ : Finset G).image sel)=M)
    (hdis : ∀ p q,group (C.origin p)≠group (C.origin q)→Disjoint (C.cloned p) (C.cloned q))
    (S : ∀ g,SupportedPlane (fun p : {p // group (C.origin p)=g} => C.cloned p.1)
      (fun p => C.weight p.1)) :
    ∀ e v,v∈ed e→cap v=1 := by
  classical
  intro e v hv
  obtain ⟨p₀,hp⟩ := C.origin_surjective_on_positive e (hx e)
  have hpv : v∈ed (C.origin p₀) := by rwa [hp]
  have hInj := (C.origin_bijective_of_supported_planes (fun p => group (C.origin p)) hx hdis S).1
  obtain ⟨a,d,ha,hd,had,hv',hI⟩ :=
    C.projected_plane_two_lines group hInj p₀ v hpv (S (group (C.origin p₀)))
  have hv₀ : (C.cloned p₀).Nonempty := by
    have H : v∈(C.cloned p₀).image C.vertex := by simpa [C.origin_proj] using hpv
    obtain ⟨u,hu,_⟩ := Finset.mem_image.mp H
    exact ⟨u,hu⟩
  obtain ⟨v₀,hv₀⟩ := hv₀
  exact capacity_plane_through_vertex_forces_one ed cap group price M hBound
    (C.projected_plane_capacity group hx hdis) hSelect (group (C.origin p₀)) v
    a d ha hd had hv' hI (fun g _ => C.projected_plane_avoids group g v v₀ (S g)) (hprice d)

#print axioms CloneRefinement.projected_planes_force_unit_capacities
end
end FKS
