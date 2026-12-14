import Suite.FKSGroupCapacityNonSingleton
import Suite.FKSGroupCapacityOptimalPlane
import Suite.FKSGroupCapacityCollapseSupport

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- With no singletons, the positive support of a basic capacitated
equality point can meet a vertex only at capacity one. -/
theorem capacity_basic_positive_nonsingletons_require_unit
    (ed : E→Finset V) (b : V→ℕ) (x price : E→ℝ)
    (hr : ∀ e,2≤(ed e).card) (hx : ∀ e,0<x e) (hp : ∀ e,0<price e)
    (Hbasic : x∈(capacitySet ed b).extremePoints ℝ)
    (hS : SupportsCapacityPrice ed b price (fun e => discount (ed e).card*x e)) :
    ∀ e v,v∈ed e→b v=1 := by
  classical
  have hFeas : CapacityFeasible ed b x := Hbasic.1
  have hne (e : E) : (ed e).Nonempty := Finset.card_pos.mp (by have H := hr e; omega)
  obtain ⟨A⟩ := capacity_nonsingleton_placement ed b x (fun e => ⟨hx e,(hFeas.1 e).2⟩) hr hFeas.2
  let F := A.fill (fun e => (hx e).le)
  let C₀ := F.buildRefinement (fun e => (hx e).le)
  let C := C₀.positiveSubrefinement
  let M := ∑ e,price e*(discount (ed e).card*x e)
  let w (p : {p : F.Piece // 0<C₀.weight p}) := price (C.origin p)
  have hCL (m) (hm : Matching C.cloned m) : matchingScore w m≤M := by
    have H := C.lift_support_price price hS m hm
    rw [C.lift_fractional_price_exact] at H
    exact H
  have hFF : C.weight∈optimalFracFace C.cloned w M := by
    refine ⟨C.weight_feasible,?_⟩
    change adjustedPrice C.cloned w C.weight=M
    rw [adjustedPrice_eval]
    exact C.lift_fractional_price_exact price
  have hClass := positive_nonsingleton_optimum_planes C.cloned C.weight w M
    (fun p => C.origin_rank p ▸ hr (C.origin p))
    C₀.positiveSubrefinement_weight_pos (fun p => hp (C.origin p)) hCL hFF
  obtain ⟨hd,hflat,hgeo⟩ := actual_clone_blocks_geometry C.cloned C.weight w hClass
  let group := classifyCloneBlock C.cloned
  letI : DecidableEq (CloneBlock C.cloned) := Subtype.instDecidableEq
  let k (g : CloneBlock C.cloned) := (hgeo g).choose
  let S (g : CloneBlock C.cloned) := (hgeo g).choose_spec.1.choose
  have hK (g : CloneBlock C.cloned) : (S g).k=k g := (hgeo g).choose_spec.1.choose_spec
  have Hm (g : CloneBlock C.cloned) (B : _) (hb : B∈cloneBlockShapes C.cloned group g) :
      (∑ p∈Finset.univ.filter (fun p => group p=g ∧ C.cloned p=B),C.weight p)=1/(k g:ℝ) := by
    have hEq : Finset.univ.filter (fun p => group p=g ∧ C.cloned p=B) =
        g.1.filter (fun p => C.cloned p=B) := by
      ext p
      simp [group,cloneBlock_mem_iff C.cloned C.weight w hClass g p]
    rw [hEq]
    exact (hgeo g).choose_spec.2 B hb
  obtain ⟨D,label,hO,hW,hD,hP,hS'⟩ :=
    C.collapse_supported_shape_planes group k price hx hne Hbasic hd hflat S hK Hm
  have hD' : ∀ p q,label (D.origin p)≠label (D.origin q)→Disjoint (D.cloned p) (D.cloned q) := by
    rw [hO]
    exact hD
  have hP' : ∀ p q,label (D.origin p)=label (D.origin q)→price (D.origin p)=price (D.origin q) := by
    rw [hO]
    exact hP
  have S' : ∀ g,SupportedPlane (fun p : {p // label (D.origin p)=g} => D.cloned p.1)
      (fun p => D.weight p.1) := by
    rw [hO,hW]
    exact fun g => (hS' g).some
  have hSel := D.projected_plane_selections_optimal label price hne hp hS hD' hP' hx S'
  exact D.projected_planes_force_unit_capacities label price M hx hp hS hSel hD' S'

#print axioms capacity_basic_positive_nonsingletons_require_unit
end
end FKS
