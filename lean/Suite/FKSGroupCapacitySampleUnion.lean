import Suite.FKSGroupCapacityDegree
import Suite.FKSGroupCapacityJointLaw

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {E V : Type} [DecidableEq E] [Fintype E] [DecidableEq V] [Fintype V]

abbrev BigEdge (ed : E → Finset V) := {e : E // 2≤(ed e).card}
abbrev OneEdge (ed : E → Finset V) (v : V) := {e : E // ed e={v}}

def capacityCombinedSample (ed : E→Finset V) (large : Finset (BigEdge ed))
    (single : ∀ v,Finset (OneEdge ed v)) : Finset E :=
  (large.image Subtype.val) ∪ (Finset.univ.biUnion (fun v => (single v).image Subtype.val))

theorem capacityCombinedMem_large (ed : E→Finset V) (large : Finset (BigEdge ed))
    (single : ∀ v,Finset (OneEdge ed v)) (e : BigEdge ed) :
    e.1∈capacityCombinedSample ed large single ↔ e∈large := by
  classical
  unfold capacityCombinedSample
  constructor
  · intro H
    rcases Finset.mem_union.mp H with H|H
    · obtain ⟨f,hf,H⟩ := Finset.mem_image.mp H
      simpa only [show f=e from Subtype.ext H] using hf
    · obtain ⟨v,_,H⟩ := Finset.mem_biUnion.mp H
      obtain ⟨f,hf,H⟩ := Finset.mem_image.mp H
      have Hrank := e.2
      rw [← H,f.2] at Hrank
      simp at Hrank
  · intro H
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ H)

theorem capacityCombinedMem_single (ed : E→Finset V) (large : Finset (BigEdge ed))
    (single : ∀ v,Finset (OneEdge ed v)) (v : V) (e : OneEdge ed v) :
    e.1∈capacityCombinedSample ed large single ↔ e∈single v := by
  classical
  unfold capacityCombinedSample
  constructor
  · intro H
    rcases Finset.mem_union.mp H with H|H
    · obtain ⟨f,hf,H⟩ := Finset.mem_image.mp H
      have Hrank := f.2
      rw [H,e.2] at Hrank
      simp at Hrank
    · obtain ⟨w,_,H⟩ := Finset.mem_biUnion.mp H
      obtain ⟨f,hf,H⟩ := Finset.mem_image.mp H
      have hvw : w=v := Finset.singleton_inj.mp (f.2.symm.trans (congrArg ed H |>.trans e.2))
      subst w
      simpa only [show f=e from Subtype.ext H] using hf
  · intro H
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _,Finset.mem_image_of_mem _ H⟩)

theorem capacityCombinedDegree (ed : E→Finset V) (large : Finset (BigEdge ed))
    (single : ∀ v,Finset (OneEdge ed v)) (v : V) :
    projectedDegree ed (capacityCombinedSample ed large single) v =
      projectedDegree (fun e : BigEdge ed => ed e.1) large v+(single v).card := by
  classical
  let ll := large.filter (fun e => v∈ed e.1)
  have H : (capacityCombinedSample ed large single).filter (fun e => v∈ed e) =
      ll.image Subtype.val ∪ (single v).image Subtype.val := by
    ext e
    constructor
    · intro he
      obtain ⟨he,hv⟩ := Finset.mem_filter.mp he
      rcases Finset.mem_union.mp he with H|H
      · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp H
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,hv⟩,rfl⟩)
      · obtain ⟨w,hw,H⟩ := Finset.mem_biUnion.mp H
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp H
        have hvw : v=w := by simpa [u.2] using hv
        subst w
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)
    · intro H
      rcases Finset.mem_union.mp H with H|H
      · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp H
        obtain ⟨hu,hv⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_filter.mpr ⟨(capacityCombinedMem_large ed large single u).mpr hu,hv⟩
      · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp H
        exact Finset.mem_filter.mpr ⟨(capacityCombinedMem_single ed large single v u).mpr hu,by simp [u.2]⟩
  have HD : Disjoint (ll.image Subtype.val) ((single v).image Subtype.val) := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j,hj,H⟩ := Finset.mem_image.mp hf
    have Hr := i.2
    rw [← H,j.2] at Hr
    simp at Hr
  unfold projectedDegree
  rw [H,Finset.card_union_of_disjoint HD,Finset.card_image_of_injective _ Subtype.val_injective,
    Finset.card_image_of_injective _ Subtype.val_injective]

/-- Push an arbitrary finite law along a capacity-respecting sample map. -/
theorem pushWeights_capacity_law {J : Type} [Fintype J]
    (ed : E→Finset V) (cap : V→ℕ) (sample : J→Finset E) (w : J→ℝ)
    (hn : ∀ j,0≤w j) (hs : (∑ j,w j)=1)
    (hm : ∀ j,0<w j→CapacityMatching ed cap (sample j)) :
    CapacityLaw ed cap (pushWeights sample w) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro m
    unfold pushWeights
    apply Finset.sum_nonneg
    intro j _
    split <;> simp [hn]
  · unfold pushWeights
    rw [Finset.sum_comm]
    simp [hs]
  · intro m hpos
    by_contra H
    have hz (i : J) : (if sample i=m then w i else (0:ℝ))=0 := by
      by_cases heq : sample i=m
      · have hi : w i=0 := le_antisymm
          (le_of_not_gt (fun h => H (heq ▸ hm i h))) (hn i)
        simp [heq,hi]
      · simp [heq]
    simp [pushWeights,hz] at hpos

#print axioms capacityCombinedDegree
#print axioms pushWeights_capacity_law
end
end FKS
