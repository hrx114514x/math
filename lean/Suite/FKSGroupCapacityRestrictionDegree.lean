import Suite.FKSGroupCapacityRestrictionSample
import Suite.FKSGroupCapacityScore

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem capacity_restricted_subfamily_degree (ed : E→Finset V)
    (P : E→Prop) [DecidablePred P] (x : E→ℝ) (m : Finset {e // P e}) (v : V) :
    projectedDegree ed ((m.image Subtype.val)∪capacityForcedOutside P x) v =
      projectedDegree (fun e : {e // P e} => ed e.1) m v+
        projectedDegree ed (capacityForcedOutside P x) v := by
  classical
  let forced := capacityForcedOutside P x
  let n := m.image Subtype.val
  have Hdis : Disjoint n forced := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp hf).2.1 q.2
  change projectedDegree ed (n∪forced) v= _
  have Hfilter : ((n∪forced).filter (fun e => v∈ed e))=
      n.filter (fun e => v∈ed e)∪forced.filter (fun e => v∈ed e) := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_union]
    tauto
  have hd' : Disjoint (n.filter (fun e => v∈ed e)) (forced.filter (fun e => v∈ed e)) := by
    apply Finset.disjoint_left.mpr
    intro e h₁ h₂
    exact (Finset.disjoint_left.mp Hdis) (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1
  have Hf : n.filter (fun e => v∈ed e)=(m.filter (fun e => v∈ed e.1)).image Subtype.val := by
    ext e
    simp only [n,Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨u,hu,rfl⟩,hv⟩
      exact ⟨u,⟨hu,hv⟩,rfl⟩
    · rintro ⟨u,⟨hu,hv⟩,rfl⟩
      exact ⟨⟨u,hu,rfl⟩,hv⟩
  unfold projectedDegree
  rw [Hfilter,Finset.card_union_of_disjoint hd',Hf,Finset.card_image_of_injective _ Subtype.val_injective]

theorem capacity_restricted_subfamily_iff (ed : E→Finset V) (b : V→ℕ)
    (P : E→Prop) [DecidablePred P] (x : E→ℝ)
    (hforce : CapacityMatching ed b (capacityForcedOutside P x))
    (m : Finset {e // P e}) :
    CapacityMatching ed b ((m.image Subtype.val)∪capacityForcedOutside P x) ↔
    CapacityMatching (fun e : {e // P e} => ed e.1)
      (fun v => b v-projectedDegree ed (capacityForcedOutside P x) v) m := by
  constructor
  · intro H v
    have H' : projectedDegree ed ((m.image Subtype.val)∪capacityForcedOutside P x) v≤b v := H v
    rw [capacity_restricted_subfamily_degree] at H'
    change projectedDegree (fun e : {e // P e} => ed e.1) m v≤b v-projectedDegree ed (capacityForcedOutside P x) v
    omega
  · exact capacity_restricted_subfamily_legal ed b P x hforce m

#print axioms capacity_restricted_subfamily_iff
end
end FKS
