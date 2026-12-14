import Suite.FKSGroupCapacityLoads
import Suite.FKSGroupCapacityOriginProjection
import Suite.FKSGroupCapacityRealThinning

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

def CloneOriginDominating (ed : E→Finset V) (x : E→ℝ) (B : V→ℕ) (g : E→ℝ) : Prop :=
  ∀ (U P : Type) [DecidableEq U] [Fintype U] [DecidableEq P] [Fintype P]
    (C : CloneRefinement ed (fun v => B v+1) x U P),
      ∃ p : Finset P→ℝ,Law C.cloned p ∧
        ∀ e,g (C.origin e)*C.weight e≤marginal p e

structure CapacityOriginSeed (g : E→ℝ) (ed : E→Finset V) (x : E→ℝ) (B : V→ℕ) (u : V→ℝ) where
  J : Type
  [finite : Fintype J]
  w : J→ℝ
  base : J→Finset E
  unused : V→J→Prop
  nonneg : ∀ j,0≤w j
  norm : (∑ j,w j)=1
  degree : ∀ v j,projectedDegree ed (base j) v≤B v+1
  degree_unused : ∀ v j,unused v j→projectedDegree ed (base j) v≤B v
  zero_unused : ∀ v,u v=0→∀ j,unused v j
  unused_prob : ∀ v,1-u v≤∑ j,@ite ℝ (unused v j) (Classical.propDecidable _) (w j) 0
  marginals : ∀ e,(∑ j,if e∈base j then w j else 0)=g e*x e

theorem capacity_actual_origin_seed (g : E→ℝ)
    (edB : E→Finset V) (xB : E→ℝ) (B : V→ℕ) (u : V→ℝ)
    (hg : ∀ e,0≤g e ∧ g e≤1) (hUnit : CloneOriginDominating edB xB B g)
    (hxB : ∀ e,0≤xB e ∧ xB e≤1) (hr : ∀ e,2≤(edB e).card)
    (hu : ∀ v,0≤u v ∧ u v≤1)
    (hcap : ∀ v,(∑ e∈incidentEdges edB v,xB e)≤(B v:ℝ)+u v) :
    Nonempty (CapacityOriginSeed g edB xB B u) := by
  classical
  obtain ⟨A,hA⟩ := capacity_actual_fractional_anchors edB xB B u hxB hr
    hu hcap
  let H (e : E) := (hxB e).1
  let F := A.fill H
  let C := F.buildRefinement H
  obtain ⟨p₀,hp₀,hm₀⟩ := hUnit _ _ C
  obtain ⟨p,hp,hm⟩ := matching_law_thin_to_targets C.cloned p₀ hp₀
    (fun e => g (C.origin e)*C.weight e)
    (fun e => ⟨mul_nonneg (hg (C.origin e)).1 (C.weight_feasible.1 e),hm₀ e⟩)
  let special (v : V) : CapacityClone (fun z => B z+1) := ⟨v,0⟩
  have hUsed (v : V) : probabilitySlotUsed C.cloned p (special v)≤u v := by
    apply probabilitySlotUsed_le_load C.cloned p hp _ C.weight
    · intro e
      rw [hm]
      simpa using mul_le_mul_of_nonneg_right (hg (C.origin e)).2 (C.weight_feasible.1 e)
    · have hlim : A.limit v 0 = u v := by rw [hA v 0,if_pos rfl]
      have hload : (∑ e∈Finset.univ.filter (fun e => special v∈C.cloned e),C.weight e)
          ≤ A.limit v 0 := A.refinement_slot_load H v 0
      exact hload.trans_eq hlim
  let J := {m : Finset F.Piece // 0<p m}
  let w (j : J) := p j.1
  let base (j : J) := j.1.image C.origin
  let unused (v : V) (j : J) := special v∉j.1.biUnion C.cloned
  let deg (v : V) (j : J) := projectedDegree edB (base j) v
  have hw (j : J) : 0≤w j := j.2.le
  have hw1 : ∑ j,w j=1 := (positiveSupport_sum p hp.1 p (fun _ h => h)).trans hp.2.1
  have hdeg (v : V) (j : J) : deg v j≤B v+1 :=
    C.project_capacity_matching j.1 (hp.2.2 _ j.2) v
  have hdu (v : V) (j : J) (hj : unused v j) : deg v j≤B v :=
    clone_projected_degree_without_special B C rfl j.1 (hp.2.2 _ j.2) v hj
  have h0 (v : V) (hu : u v=0) (j : J) : unused v j :=
    zero_load_slot_absent C.cloned p hp (special v) (hu ▸ hUsed v) j.1 j.2
  have hprob (v : V) : 1-u v≤∑ j,if unused v j then w j else 0 := by
    exact (sub_le_sub_left (hUsed v) 1).trans_eq (probabilitySlotUnused_support C.cloned p (special v) hp).symm
  have hbig (e : E) : (∑ j,if e∈base j then w j else 0)=g e*xB e :=
    C.project_support_origin_marginal g p hp hm e
  exact ⟨{
    J := J
    finite := inferInstance
    w := w
    base := base
    unused := unused
    nonneg := hw
    norm := hw1
    degree := hdeg
    degree_unused := hdu
    zero_unused := h0
    unused_prob := fun v => by
      have HE : (∑ j : J,@ite ℝ (unused v j) (Classical.propDecidable _) (w j) 0) =
          ∑ j : J,if unused v j then w j else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases Hj : unused v j <;> simp [Hj]
      rw [HE]
      exact hprob v
    marginals := hbig
  }⟩

#print axioms capacity_actual_origin_seed
end
end FKS
