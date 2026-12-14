import Suite.FKSGroupCapacityRestoreGroups
import Suite.FKSEqualityPriceCone

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem capacity_group_eq_neighborhood (ed : E→Finset V) (b : V→ℕ) (x w : E→ℝ)
    (S : Finset E) (H : IsCapacitySaturatedGroup ed b x w S)
    (e : E) (he : e∈S) : closedNeighbors ed e=S := by
  classical
  rcases H with ⟨v,hE,_,hD,_⟩|⟨hP,hU⟩
  · ext f
    simp only [closedNeighbors,blockers,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro h
      by_contra hn
      exact h (hD e he f hn)
    · intro hf
      rw [hE e he,hE f hf]
      intro h
      exact (Finset.disjoint_left.mp h) (by simp : v∈({v}:Finset V)) (by simp)
  · exact saturated_group_eq_neighborhood ed x w S (Or.inr hP) e he

theorem capacity_group_price_eq (ed : E→Finset V) (b : V→ℕ) (x w : E→ℝ)
    (S : Finset E) (H : IsCapacitySaturatedGroup ed b x w S)
    (e : E) (he : e∈S) (f : E) (hf : f∈S) : w e=w f := by
  rcases H with ⟨v,_,_,_,hP⟩|⟨hP,_⟩
  · exact hP e he f hf
  · exact saturated_group_price_eq ed x w S (Or.inr hP) e he f hf

def CapacityHasSaturatedPrices (ed : E→Finset V) (b : V→ℕ) (x w : E→ℝ) : Prop :=
  (∀ e,0≤w e) ∧
    ∀ e,0<w e→∃ S,e∈S ∧ (∀ f∈S,0<w f) ∧ IsCapacitySaturatedGroup ed b x w S

theorem capacity_group_reprice (ed : E→Finset V) (b : V→ℕ) (x w w' : E→ℝ)
    (S : Finset E) (H : IsCapacitySaturatedGroup ed b x w S)
    (h : ∀ e∈S,∀ f∈S,w' e=w' f) :
    IsCapacitySaturatedGroup ed b x w' S := by
  rcases H with ⟨v,hE,hT,hI,_⟩|⟨⟨k,hG,hM,hI,_⟩,hU⟩
  · exact Or.inl ⟨v,hE,hT,hI,h⟩
  · exact Or.inr ⟨⟨k,hG,hM,hI,h⟩,hU⟩

theorem capacity_saturated_price_compare (ed : E → Finset V) (b : V→ℕ) (x w : E → ℝ)
    (he : ∀ e, (ed e).Nonempty) (hw : CapacityHasSaturatedPrices ed b x w) (p q : E → ℝ)
    (hsum : ∀ S, IsCapacitySaturatedGroup ed b x w S → (∑ e∈S,p e) ≤ ∑ e∈S,q e) :
    objective w p ≤ objective w q := by
  classical
  let W := (Finset.univ : Finset E).filter (fun e => 0 < w e)
  let key := closedNeighbors ed
  let G := W.image key
  have Ho (a : E → ℝ) : objective w a = ∑ e∈W,w e*a e := by
    unfold objective W
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases hp : 0 < w e
    · simp only [if_pos hp]
    · simp only [if_neg hp,le_antisymm (le_of_not_gt hp) (hw.1 e),zero_mul,ite_self]
  have hM (e : E) (h : e∈W) : key e∈G := Finset.mem_image_of_mem key h
  rw [Ho p,Ho q,← Finset.sum_fiberwise_of_maps_to hM (fun e => w e*p e),
    ← Finset.sum_fiberwise_of_maps_to hM (fun e => w e*q e)]
  apply Finset.sum_le_sum
  intro S hS
  obtain ⟨e,heW,hK⟩ := Finset.mem_image.mp hS
  have hePos : 0 < w e := (Finset.mem_filter.mp heW).2
  obtain ⟨T,heT,hTP,hT⟩ := hw.2 e hePos
  have hEq : T=S := (capacity_group_eq_neighborhood ed b x w T hT e heT).symm.trans hK
  subst T
  have hF : W.filter (fun j => key j=S)=S := by
    ext f
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨_,hf⟩
      rw [← hf]
      have h := he f
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.not_disjoint_iff_nonempty_inter.mpr
        (by simpa only [Finset.inter_self] using h)⟩
    · intro hf
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hTP f hf⟩,
        capacity_group_eq_neighborhood ed b x w S hT f hf⟩
  rw [hF]
  have Hw (a : E → ℝ) : (∑ j∈S,w j*a j)=w e*(∑ j∈S,a j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [capacity_group_price_eq ed b x w S hT j hj e heT]
  rw [Hw p,Hw q]
  exact mul_le_mul_of_nonneg_left (hsum S hT) hePos.le

#print axioms capacity_saturated_price_compare
end
end FKS
