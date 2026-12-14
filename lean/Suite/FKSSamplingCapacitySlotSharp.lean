import Suite.FKSSamplingCapacityAllocate
import Suite.FKSSamplingCapacityProject
import Suite.FKSGroupCapacityDegree

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable {E V P U : Type}
  [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
  [Fintype P] [DecidableEq P] [Fintype U] [DecidableEq U]

theorem cap_grid_rational_discount_le_one (k : ℕ) (hk : 1≤k) :
    rationalDiscount k≤1 := by
  by_cases h : k=1
  · simp [h,rationalDiscount]
  · have hk2 : 2≤k := by omega
    have hk' : (2:ℚ)≤k := by exact_mod_cast hk2
    have h0 : (0:ℚ)<k := by linarith
    have h1 : (1:ℚ)≤(k:ℚ)-1+1/(k:ℚ) := by
      have := (div_nonneg (zero_le_one' ℚ) h0.le)
      linarith
    exact (div_le_iff₀ (by linarith : (0:ℚ)<(k:ℚ)-1+1/(k:ℚ))).mpr (by simpa using h1)

theorem cap_grid_sharp_slot_load {m : ℕ} {ed : Fin m→Finset V} {cap : V→ℕ}
    (B : CapacityGridAnchored ed cap) (v : V) (j : Fin (cap v)) :
    let A := B.toGridSlots
    (∑ p : A.Piece, if (⟨v,j⟩ : CapacityClone cap)∈A.incidence p then A.weight p else 0)
      ≤(B.limit v j.val:ℚ)/(B.scale:ℚ) := by
  classical
  intro A
  rw [Fintype.sum_sigma]
  simp_rw [A.fiber_incidence_weight,←Finset.sum_filter,←Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by exact_mod_cast B.scale_pos.le)
  have H := B.allocation_column v j.val j.isLt
  change (∑ e∈incidentEdges ed v,(B.allocation e v j.val:ℚ))≤(B.limit v j.val:ℚ)
  exact_mod_cast H

def capGridListEvent (L : List (SamplingAtom P)) (f : Finset P→Prop) [DecidablePred f] : ℚ :=
  (L.map (fun a=>if f a.2 then a.1 else 0)).sum

theorem cap_grid_list_used_slot {cloned : P→Finset U} (L : List (SamplingAtom P))
    (hL : admissible (Matching cloned) L) (u : U) :
    capGridListEvent L (fun s=>u∈s.biUnion cloned)=
      ∑ p∈Finset.univ.filter (fun p=>u∈cloned p), LeanSuite.SamplingThinning.marginal p L := by
  classical
  let S := Finset.univ.filter (fun p=>u∈cloned p)
  induction L with
  | nil => simp [capGridListEvent,LeanSuite.SamplingThinning.marginal]
  | cons a L ih =>
    have ha := (hL a List.mem_cons_self).2
    have hT : admissible (Matching cloned) L := fun p hp=>hL p (List.mem_cons_of_mem _ hp)
    have H : (if u∈a.2.biUnion cloned then a.1 else 0)=∑ p∈S,if p∈a.2 then a.1 else 0 := by
      by_cases he : u∈a.2.biUnion cloned
      · obtain ⟨j,hj,hju⟩ := Finset.mem_biUnion.mp he
        have hS : j∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hju⟩
        rw [if_pos he,Finset.sum_eq_single_of_mem j hS,if_pos hj]
        intro p hp hne
        apply if_neg
        intro hm
        exact Finset.disjoint_left.mp (ha p hm j hj hne) (Finset.mem_filter.mp hp).2 hju
      · rw [if_neg he]
        symm
        apply Finset.sum_eq_zero
        intro p hp
        apply if_neg
        intro hm
        exact he (Finset.mem_biUnion.mpr ⟨p,hm,(Finset.mem_filter.mp hp).2⟩)
    simp only [capGridListEvent,List.map_cons,List.sum_cons,LeanSuite.SamplingThinning.marginal,Finset.sum_add_distrib]
    have T := ih hT
    change (L.map (fun a=>if u∈a.2.biUnion cloned then a.1 else 0)).sum = ∑ p∈S,_ at T
    rw [T,H]

theorem cap_grid_event_mono (L : List (SamplingAtom P)) (f g : Finset P→Prop)
    [DecidablePred f] [DecidablePred g] (hL : ∀ a∈L,0≤a.1)
    (h : ∀ a∈L,f a.2 → g a.2) :
    capGridListEvent L f≤capGridListEvent L g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have hh : (if f a.2 then a.1 else 0)≤(if g a.2 then a.1 else 0) := by
      by_cases hf : f a.2
      · simp [hf,h a List.mem_cons_self hf]
      · simp only [hf,if_false]
        split
        · exact hL a List.mem_cons_self
        · rfl
    exact add_le_add hh (ih (fun b hb=>hL b (List.mem_cons_of_mem _ hb))
      (fun b hb=>h b (List.mem_cons_of_mem _ hb)))

#print axioms cap_grid_sharp_slot_load
#print axioms cap_grid_list_used_slot
end FKS
