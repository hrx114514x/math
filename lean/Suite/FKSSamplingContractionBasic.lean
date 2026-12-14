import Suite.FKSSamplingBasicConverse
import Suite.FKSSamplingPlaneContract

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem outside_row_preserved_by_contraction (ed : E→Finset V) (x : E→ℝ) (S : Finset E)
    (v : V) (hv : v∉planeGround ed S) :
    MatroidBounds.rankLoad (fun e : {e : E // e∉S} => x e.val)
      (vertexRow (fun e => contractPlaneEdge ed S e.val) (some v)) =
        MatroidBounds.rankLoad x (vertexRow ed v) := by
  classical
  let X := {e : E // e∉S}
  let T := Finset.univ.filter (fun e => e∉S)
  have H0 (e : E) (he : e∈S) : v∉ed e :=
    fun h => hv (Finset.mem_biUnion.mpr ⟨e,he,h⟩)
  have H (e : X) : some v∈contractPlaneEdge ed S e.val ↔ v∈ed e.val := by
    simp [some_mem_contractPlaneEdge,hv]
  simp only [MatroidBounds.rankLoad,vertexRow,Finset.sum_filter,H]
  rw [← Finset.sum_subtype T (fun _ => by simp [T]) (fun e => if v∈ed e then x e else 0)]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro e _ he
  have hE : e∈S := by by_contra h; exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  simp [H0 e hE]

/-- The truly contracted instance of a basic positive solution remains
    basic and creates no singleton edges. This completes the geometry
    needed to repeat the exact one-plane reduction. -/
theorem near_plane_contraction_preserves_basic (ed : E→Finset V) (x : E→ℝ) (S : Finset E)
    (k : ℕ) (P : SupportedPlane (fun e : ↥S => ed e.val) (fun _ => 1/(k:ℝ))) (hK : P.k=k)
    (hx : x∈(fracSet ed).extremePoints ℝ) (hxp : ∀ e,0<x e)
    (hr : ∀ e,2≤(ed e).card)
    (hleak : (k:ℝ)*(rankFactor k-∑ e∈S,x e)≤1) :
    let ec (e : {e : E // e∉S}) := contractPlaneEdge ed S e.val
    let xc (e : {e : E // e∉S}) := x e.val
    xc∈(fracSet ec).extremePoints ℝ ∧ ∀ e,2≤(ec e).card := by
  classical
  let X := {e : E // e∉S}
  let ec (e : X) := contractPlaneEdge ed S e.val
  let xc (e : X) := x e.val
  let R := {v : activePlaneRow ed x // v.val∉planeGround ed S}
  have H := (actual_plane_eliminate_active ed x S k P hK hx hxp).2
  let i (v : R) : activePlaneRow ec xc :=
    ⟨some v.val.val,(outside_row_preserved_by_contraction ed x S v.val.val v.property).trans v.val.property⟩
  let L : (activePlaneRow ec xc→ℝ) →ₗ[ℝ] (R→ℝ) :=
    { toFun := fun f v => f (i v), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hE (e : X) (v : R) : incidence ec (i v).val e = incidence ed v.val.val e.val := by
    have H : some v.val.val∈ec e ↔ v.val.val∈ed e.val := by
      simp [ec,some_mem_contractPlaneEdge,v.property]
    simp [i,incidence,H,ec,some_mem_contractPlaneEdge,v.property]
  have hI : LinearIndependent ℝ (fun e : X => fun v : activePlaneRow ec xc => incidence ec v.val e) := by
    apply LinearIndependent.of_comp L
    have HL : (⇑L ∘ fun e : X => fun v : activePlaneRow ec xc => incidence ec v.val e) =
        (fun e : X => fun v : R => incidence ed v.val.val e.val) :=
      funext (fun e => funext (hE e))
    rw [HL]
    exact H
  refine ⟨active_columns_independent_implies_basic ec xc
    (contractPlane_feasible ed x S k hx.1 P hK hleak) hI,?_⟩
  intro e
  have hExists : ∃ v : R,v.val.val∈ed e.val := by
    by_contra! hNo
    have HE : (fun v : R => incidence ed v.val.val e.val)=0 := by
      funext v
      simp [incidence,hNo v]
    exact H.ne_zero e HE
  obtain ⟨v,hv⟩ := hExists
  by_cases hT : planeTouches ed S e.val
  · have h1 : none∈ec e := (none_mem_contractPlaneEdge ed S _).mpr hT
    have h2 : some v.val.val∈ec e := (some_mem_contractPlaneEdge ed S _ _).mpr ⟨hv,v.property⟩
    exact Finset.one_lt_card_iff.mpr ⟨none,some v.val.val,h1,h2,by simp⟩
  · have hD : Disjoint (ed e.val) (planeGround ed S) := by
      apply Finset.disjoint_left.mpr
      intro v hv hW
      exact hT ⟨v,Finset.mem_inter.mpr ⟨hW,hv⟩⟩
    change (contractPlaneEdge ed S e.val).card≥2
    rw [contractPlaneEdge,if_neg hT,Finset.union_empty,Finset.card_map,Finset.sdiff_eq_self_iff_disjoint.mpr hD]
    exact hr e.val

#print axioms near_plane_contraction_preserves_basic
end
end FKS
