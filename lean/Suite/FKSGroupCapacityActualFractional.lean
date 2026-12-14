import Suite.FKSGroupCapacitySlotPlacement
import Suite.FKSGroupCapacityFractionalSlot
import Suite.FKSGroupCapacityAnchorChoice

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {E V : Type} [DecidableEq E] [Fintype E] [DecidableEq V] [Fintype V]

/-- The actual sorted anchor choice and integer/fractional slot packing
produce a physical allocation before any rank-preserving splitting. -/
theorem capacity_actual_fractional_anchors
    (ed : E → Finset V) (x : E→ℝ) (B : V→ℕ) (u : V→ℝ)
    (hx : ∀ e, 0≤x e ∧ x e≤1) (hr : ∀ e, 2≤(ed e).card)
    (hu : ∀ v, 0≤u v ∧ u v≤1)
    (hcap : ∀ v, (∑ e∈incidentEdges ed v,x e)≤(B v:ℝ)+u v) :
    ∃ A : AnchorPlacement ed (fun v => B v+1) x,
      ∀ v j, A.limit v j = if j=0 then u v else 1 := by
  classical
  obtain ⟨anchor,hanchor,Hbudget⟩ := capacity_designated_light_anchors ed x (fun e => (hx e).1) hr
  let T (v : V) := Finset.univ.filter (fun e => anchor e=v)
  let limit (v : V) (j : Fin (B v+1)) : ℝ := if j=0 then u v else 1
  have hlimit (v : V) (j : Fin (B v+1)) : limit v j≤1 := by
    by_cases H : j=0 <;> simp [limit,H,(hu v).2]
  have hφ (v : V) :
      ∃ φ : ↥(T v)→Fin (B v+1), ∀ j,placedSlotLoad x (T v) φ j≤limit v j := by
    by_cases hN : (T v).Nonempty
    · obtain ⟨e,he,hmax,H⟩ := Hbudget v (T v) (fun e he => (Finset.mem_filter.mp he).2) hN
      obtain ⟨φ,H0,HS⟩ := paired_jobs_to_fractional_slot x (T v) (B v) (u v)
        (fun e _ => hx e) (hu v).1 (hu v).2 e he (H.trans (hcap v))
      refine ⟨φ,?_⟩
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa [limit] using H0
      · simpa [limit,Fin.succ_ne_zero j] using HS j
    · let φ : ↥(T v)→Fin (B v+1) := fun _ => 0
      letI : IsEmpty (↥(T v)) := ⟨fun e => hN ⟨e.1,e.2⟩⟩
      refine ⟨φ,?_⟩
      intro j
      by_cases H : j=0 <;> simp [φ,placedSlotLoad,limit,H,(hu v).1]
  let φ (v : V) := (hφ v).choose
  have Hφ (v : V) (j : Fin (B v+1)) := (hφ v).choose_spec j
  have HC (v : V) : (∑ e∈incidentEdges ed v,x e)≤∑ j,limit v j := by
    unfold limit
    rw [sum_unit_slots_special]
    exact hcap v
  exact ⟨anchorPlacement_of_individual_slots anchor hanchor φ limit hlimit Hφ HC,fun _ _ => rfl⟩

#print axioms capacity_actual_fractional_anchors
end
end FKS
