import Suite.FKSGroupCapacityScore
import Suite.FKSGroupCapacityFill

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem capacityMatching_subtype_image (ed : E→Finset V) (b : V→ℕ)
    (P : E→Prop) (m : Finset {e // P e}) :
    CapacityMatching (fun e : {e // P e} => ed e.1) b m ↔
      CapacityMatching ed b (m.image Subtype.val) := by
  classical
  have H (v : V) : (m.image Subtype.val).filter (fun e => v∈ed e) =
      (m.filter (fun e => v∈ed e.1)).image Subtype.val := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨u,hu,rfl⟩,hv⟩
      exact ⟨u,⟨hu,hv⟩,rfl⟩
    · rintro ⟨u,⟨hu,hv⟩,rfl⟩
      exact ⟨⟨u,hu,rfl⟩,hv⟩
  simp only [CapacityMatching,H,Finset.card_image_of_injective _ Subtype.val_injective]

theorem capacityFeasible_restrict (ed : E→Finset V) (b : V→ℕ)
    (P : E→Prop) [DecidablePred P] (x : E→ℝ) (hx : CapacityFeasible ed b x) :
    CapacityFeasible (fun e : {e // P e} => ed e.1) b (fun e => x e.1) := by
  classical
  refine ⟨fun e => hx.1 e.1,fun v => ?_⟩
  rw [Finset.sum_filter]
  rw [← Finset.sum_subtype (Finset.univ.filter P) (fun e => by simp)
    (fun e => if v∈ed e then x e else 0)]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset P _) ?_).trans ?_
  · intro e _ _
    split
    · exact (hx.1 e).1
    · rfl
  · simpa only [Finset.sum_filter] using hx.2 v

theorem capacity_support_restrict_zero_price (ed : E→Finset V) (b : V→ℕ)
    (x w : E→ℝ) (P : E→Prop) [DecidablePred P]
    (hZero : ∀ e,¬P e→w e=0)
    (hS : SupportsCapacityPrice ed b w (fun e => discount (ed e).card*x e)) :
    SupportsCapacityPrice (fun e : {e // P e} => ed e.1) b (fun e => w e.1)
      (fun e => discount (ed e.1).card*x e.1) := by
  classical
  intro m hm
  have HS := hS (m.image Subtype.val) ((capacityMatching_subtype_image ed b P m).mp hm)
  have HPrice : capacityPrice w (m.image Subtype.val)=capacityPrice (fun e : {e // P e} => w e.1) m :=
    Finset.sum_image Subtype.val_injective.injOn
  rw [HPrice] at HS
  have Hobj : (∑ e,w e*(discount (ed e).card*x e)) =
      ∑ e : {e // P e},w e.1*(discount (ed e.1).card*x e.1) := by
    rw [← Finset.sum_subtype (Finset.univ.filter P) (fun e => by simp)
      (fun e => w e*(discount (ed e).card*x e)),Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases H : P e
    · simp [H]
    · simp [H,hZero e H]
  rwa [Hobj] at HS

#print axioms capacity_support_restrict_zero_price
end
end FKS
