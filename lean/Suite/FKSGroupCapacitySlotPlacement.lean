import Suite.FKSGroupCapacityFill
import Suite.FKSGroupCapacitySlots

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {E V : Type} [DecidableEq E] [Fintype E] [DecidableEq V] [Fintype V]
variable {ed : E → Finset V} {cap : V→ℕ} {x : E→ℝ}

/-- Package physically fitted jobs at each selected anchor into the
dependent slot placement used by the proportional fill. -/
def anchorPlacement_of_individual_slots
    (anchor : E→V) (hanchor : ∀ e, anchor e∈ed e)
    (φ : (v : V) → ↥(Finset.univ.filter (fun e => anchor e=v)) → Fin (cap v))
    (limit : (v : V) → Fin (cap v) → ℝ)
    (hlimit : ∀ v j,limit v j≤1)
    (hφ : ∀ v j,placedSlotLoad x (Finset.univ.filter (fun e => anchor e=v)) (φ v) j≤limit v j)
    (hcap : ∀ v, (∑ e∈incidentEdges ed v,x e)≤∑ j,limit v j) :
    AnchorPlacement ed cap x := by
  classical
  let T (v : V) := Finset.univ.filter (fun e => anchor e=v)
  have self_mem (e : E) : e ∈ T (anchor e) := by simp [T]
  let selected (e : E) (v : V) : Option (Fin (cap v)) :=
    if hv : anchor e=v then some (φ v ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩) else none
  let anchor_slot (e : E) := φ (anchor e) ⟨e,self_mem e⟩
  refine ⟨anchor,hanchor,anchor_slot,selected,?_,limit,hlimit,?_,hcap⟩
  · intro e
    simp [selected,anchor_slot]
  · intro v j
    let f (e : E) := if H : e∈T v then if φ v ⟨e,H⟩=j then x e else 0 else 0
    have HQ : (∑ e∈T v,f e)≤limit v j := (Finset.sum_subtype (T v) (fun _ => Iff.rfl) f).trans_le (by
      have H := hφ v j
      unfold placedSlotLoad at H
      convert H using 1
      apply Finset.sum_congr rfl
      intro e _
      simp [f,e.2])
    change (∑ e ∈ T v, (if H : e∈T v then if φ v ⟨e,H⟩=j then x e else 0 else 0)) ≤ limit v j at HQ
    have Hed : (∑ e ∈ incidentEdges ed v, if selected e v = some j then x e else 0) =
        ∑ e ∈ T v,(if H : e∈T v then if φ v ⟨e,H⟩=j then x e else 0 else 0) := by
      unfold incidentEdges T
      rw [Finset.sum_filter,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      by_cases H : anchor e=v
      · have HE : v∈ed e := H ▸ hanchor e
        simp [selected,T,H,HE]
      · simp [selected,T,H]
    unfold designatedLoad
    rw [Hed]
    exact HQ

theorem sum_unit_slots_special (B : ℕ) (u : ℝ) :
    (∑ j : Fin (B+1),if j=0 then u else 1) = (B:ℝ)+u := by
  classical
  let f (j : Fin (B+1)) : ℝ := if j=0 then u else 1
  have H := Finset.sum_erase_add (Finset.univ : Finset (Fin (B+1))) f (Finset.mem_univ 0)
  have Hsum : (∑ j ∈ (Finset.univ : Finset (Fin (B+1))).erase 0,f j)=(B:ℝ) := by
    have H' : (∑ j ∈ (Finset.univ : Finset (Fin (B+1))).erase 0, f j) =
        ∑ _j ∈ (Finset.univ : Finset (Fin (B+1))).erase 0,(1:ℝ) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [f,(Finset.mem_erase.mp hj).1]
    rw [H']
    simp [Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin (B+1))),nsmul_eq_mul]
  rw [Hsum] at H
  simpa [f] using H.symm

end
end FKS
