import Suite.FKSGroupCapacityRestrictBasic
import Suite.FKSGroupCapacityScore

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem capacity_restriction_weighted_price_eq (ed : E→Finset V)
    (P : E→Prop) [DecidablePred P] (x w : E→ℝ)
    (hbin : ∀ e,¬P e→x e=0 ∨ x e=1)
    (hone : ∀ e∈capacityForcedOutside P x,(ed e).card=1) :
    (∑ e,w e*(discount (ed e).card*x e)) =
      (∑ e : {e // P e},w e.1*(discount (ed e.1).card*x e.1)) +
        capacityPrice w (capacityForcedOutside P x) := by
  classical
  let f (e : E) := w e*(discount (ed e).card*x e)
  change (∑ e,f e)=(∑ e : {e // P e},f e.1)+_
  rw [← Finset.sum_subtype (Finset.univ.filter P) (fun e => by simp) f]
  simp only [capacityPrice,capacityForcedOutside,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases H : P e
  · simp [capacityForcedOutside,H,Finset.sum_filter]
  · rcases hbin e H with h0|h1
    · simp [capacityForcedOutside,Finset.sum_filter,H,h0,f]
    · have Hem : e∈capacityForcedOutside P x := by simp [capacityForcedOutside,H,h1]
      simp [capacityForcedOutside,Finset.sum_filter,H,h1,f,hone e Hem,discount,rankFactor]

theorem capacity_restricted_supporting_price (ed : E→Finset V) (b : V→ℕ)
    (P : E→Prop) [DecidablePred P] (x w : E→ℝ)
    (hbin : ∀ e,¬P e→x e=0 ∨ x e=1)
    (hone : ∀ e∈capacityForcedOutside P x,(ed e).card=1)
    (hforce : CapacityMatching ed b (capacityForcedOutside P x))
    (Hs : SupportsCapacityPrice ed b w (fun e => discount (ed e).card*x e)) :
    let br (v : V) := b v-projectedDegree ed (capacityForcedOutside P x) v
    SupportsCapacityPrice (fun e : {e // P e} => ed e.1) br (fun e => w e.1)
      (fun e => discount (ed e.1).card*x e.1) := by
  classical
  let forced := capacityForcedOutside P x
  change SupportsCapacityPrice (fun e : {e // P e} => ed e.1)
    (fun v => b v-projectedDegree ed forced v) (fun e => w e.1)
    (fun e => discount (ed e.1).card*x e.1)
  intro m hm
  let n := m.image Subtype.val
  have Hdis : Disjoint n forced := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp hf).2.1 q.2
  have Hcap : CapacityMatching ed b (n∪forced) := by
    intro v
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
    rw [Hfilter,Finset.card_union_of_disjoint hd',Hf,Finset.card_image_of_injective _ Subtype.val_injective]
    have HG := hm v
    change (m.filter (fun e => v∈ed e.1)).card≤b v-(forced.filter (fun e => v∈ed e)).card at HG
    have HF := hforce v
    change (forced.filter (fun e => v∈ed e)).card≤b v at HF
    omega
  have HP := Hs (n∪forced) Hcap
  change (∑ e∈n∪forced,w e)≤_ at HP
  rw [Finset.sum_union Hdis,capacity_restriction_weighted_price_eq ed P x w hbin hone] at HP
  have HH : (∑ e∈n,w e)=capacityPrice (fun e : {e // P e} => w e.1) m := by
    unfold n capacityPrice
    exact Finset.sum_image Subtype.val_injective.injOn
  rw [HH] at HP
  exact le_of_add_le_add_right HP

#print axioms capacity_restricted_supporting_price
end
end FKS
