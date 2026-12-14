import Suite.FKSSamplingCapacitySlotSharp

namespace FKS
open scoped BigOperators
open LeanSuite.SamplingThinning
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false

variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V]
variable {ed : Fin m→Finset V} {cap : V→ℕ}

theorem cap_grid_excess_requires_fixed_slot (B : CapacityGridAnchored ed cap)
    (M : Finset B.toGridSlots.Piece) (hM : Matching B.toGridSlots.incidence M)
    (v : V) (j : Fin (cap v)) (h : cap v≤projectedDegree ed (M.image Sigma.fst) v) :
    (⟨v,j⟩ : CapacityClone cap)∈M.biUnion B.toGridSlots.incidence := by
  classical
  let A := B.toGridSlots
  let s : CapacityClone cap := ⟨v,j⟩
  let U := (Finset.univ : Finset (CapacityClone cap)).filter (fun z=>z.1=v)
  by_contra hg
  have hsub : ((M.biUnion A.incidence).filter (fun z=>z.1=v))⊆U.erase s := by
    intro z hz
    obtain ⟨hm,hv⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_erase.mpr ⟨fun H=>hg (by change s∈M.biUnion A.incidence; rwa [←H]),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩
  have hs : s∈U := by simp [s,U]
  have hSz : (U.erase s).card=cap v-1 := by
    rw [Finset.card_erase_of_mem hs]
    unfold U
    rw [capacityClone_slots]
  have hh := A.toCloneRefinement.projected_degree_le_used M hM v
  change projectedDegree ed (M.image Sigma.fst) v≤((M.biUnion A.incidence).filter (fun z=>z.1=v)).card at hh
  have hCard := (hh.trans (Finset.card_le_card hsub)).trans_eq hSz
  have hj := j.isLt
  omega

theorem cap_grid_full_degree_probability (B : CapacityGridAnchored ed cap)
    (L : List (SamplingAtom B.toGridSlots.Piece))
    (hL : admissible (Matching B.toGridSlots.incidence) L)
    (hM : ∀ p,LeanSuite.SamplingThinning.marginal p L=
      rationalDiscount (B.toGridSlots.incidence p).card*B.toGridSlots.weight p)
    (v : V) (j : Fin (cap v)) :
    capGridListEvent (capacityProjectedList Sigma.fst L)
      (fun T=>cap v≤projectedDegree ed T v)≤(B.limit v j.val:ℚ)/(B.scale:ℚ) := by
  classical
  let A := B.toGridSlots
  let u : CapacityClone cap := ⟨v,j⟩
  calc
    _ = capGridListEvent L (fun T=>cap v≤projectedDegree ed (T.image Sigma.fst) v) := by
      simp [capGridListEvent,capacityProjectedList,List.map_map,Function.comp_def]
    _ ≤ capGridListEvent L (fun s=>u∈s.biUnion A.incidence) := by
      apply cap_grid_event_mono L _ _ (fun a ha=>(hL a ha).1)
      intro a ha h
      exact cap_grid_excess_requires_fixed_slot B a.2 (hL a ha).2 v j h
    _ = ∑ p∈Finset.univ.filter (fun p=>u∈A.incidence p),
          LeanSuite.SamplingThinning.marginal p L := cap_grid_list_used_slot L hL u
    _ ≤ ∑ p∈Finset.univ.filter (fun p=>u∈A.incidence p), A.weight p := by
      apply Finset.sum_le_sum
      intro p _
      rw [hM p]
      conv_rhs => rw [←one_mul (A.weight p)]
      apply mul_le_mul_of_nonneg_right
      · apply cap_grid_rational_discount_le_one
        rw [A.incidence_rank]
        exact Finset.card_pos.mpr ⟨A.anchor p.1,A.anchor_mem p.1⟩
      · exact div_nonneg (by positivity) (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_filter]
      exact cap_grid_sharp_slot_load B v j

#print axioms cap_grid_full_degree_probability
end FKS
