import Suite.FKSEqualityMinPlaneWeights
import Suite.FKSEqualityRestriction

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def rowLoadMap (ed : E → Finset V) (v : V) : (E → ℝ) →L[ℝ] ℝ :=
  ∑ e ∈ vertexRow ed v, ContinuousLinearMap.proj e

theorem rowLoadMap_eval (ed : E → Finset V) (v : V) (x : E → ℝ) :
    rowLoadMap ed v x = ∑ e ∈ vertexRow ed v, x e := by simp [rowLoadMap,ContinuousLinearMap.sum_apply]

theorem basic_min_plane_point_tight (ed : E → Finset V) (w : E → ℝ) (M : ℝ)
    (z : E → ℝ) (hrank : ∀ e, 2 ≤ (ed e).card) (hw : ∀ e, 0 < w e)
    (ht : ∀ m, Matching ed m → matchingScore w m ≤ M)
    (hz : z ∈ (fracSet ed).extremePoints ℝ) (hprice : adjustedPrice ed w z=M)
    (e : E) (hmin : ∀ g, (ed e).card ≤ (ed g).card)
    (f : E) (hf : minPlaneMember ed e f) (v : V) (hv : v∈ed f) :
    rowLoadMap ed v z=1 := by
  classical
  obtain ⟨L,a,b,ha,heq,⟨P,hK⟩,hClass,hIso,hCover⟩ :=
    basic_min_plane_member_iff ed w M z hrank hw ht hz hprice e hmin
  obtain ⟨g,hLg,hge⟩ := hCover f hf
  let Z := {j : E // 0 < z j}
  let C := {j : Z // L j=.inl b}
  let edges (j : C) : Finset V := ed j.val.val
  let eC : C ↪ E := ⟨fun j => j.val.val,fun i j h => Subtype.ext (Subtype.ext h)⟩
  have hVc : v ∈ usedVertices edges := by
    apply Finset.mem_biUnion.mpr
    refine ⟨⟨g,hLg⟩,Finset.mem_univ _,?_⟩
    change v∈ed g.val
    rwa [hge]
  have hTight := (P.tight_points v hVc).2
  change (∑ j ∈ vertexRow edges v,z j.val.val)=1 at hTight
  have hsub : (vertexRow edges v).map eC ⊆ vertexRow ed v := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have H := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hz.1.1 j)
  rw [Finset.sum_map] at H
  change (∑ j ∈ vertexRow edges v,z j.val.val) ≤ _ at H
  rw [hTight] at H
  rw [rowLoadMap_eval]
  exact le_antisymm (hz.1.2 v) H

theorem min_plane_point_tight (ed : E → Finset V) (w : E → ℝ) (M : ℝ)
    (x : E → ℝ) (hrank : ∀ e, 2 ≤ (ed e).card) (hw : ∀ e, 0 < w e)
    (ht : ∀ m, Matching ed m → matchingScore w m ≤ M)
    (hx : x ∈ optimalFracFace ed w M) (e : E) (hmin : ∀ g, (ed e).card ≤ (ed g).card)
    (f : E) (hf : minPlaneMember ed e f) (v : V) (hv : v∈ed f) :
    rowLoadMap ed v x=1 := by
  let L := rowLoadMap ed v
  let U : Set (E → ℝ) := L ⁻¹' {1}
  have he (g : E) : (ed g).Nonempty := Finset.card_pos.mp (by have H := hrank g; omega)
  have hE := optimalFracFace_extreme ed w M he ht ⟨x,hx⟩
  exact optimalFracFace_from_basic ed w M he (target:=U)
    (isClosed_singleton.preimage L.continuous)
    ((convex_singleton _).linear_preimage L.toLinearMap)
    (fun z hz => basic_min_plane_point_tight ed w M z hrank hw ht
      (hE.extremePoints_subset_extremePoints hz) hz.1.2 e hmin f hf v hv) hx

#print axioms min_plane_point_tight
end
end FKS
