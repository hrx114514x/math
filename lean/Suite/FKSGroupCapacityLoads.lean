import Suite.FKSGroupCapacityAssembleSingleton
import Suite.FKSGroupCapacityActualFractional
import Suite.FKSGroupCapacitySlotProbability
import Mathlib.Algebra.Order.Floor.Semiring

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem capacity_load_split (ed : E→Finset V) (x : E→ℝ)
    (he : ∀ e,(ed e).Nonempty) (v : V) :
    (∑ e ∈ incidentEdges (fun e : BigEdge ed => ed e.1) v,x e.1) +
      (∑ e : OneEdge ed v,x e.1) = ∑ e ∈ incidentEdges ed v,x e := by
  classical
  simp only [incidentEdges,Finset.sum_filter]
  change (∑ e : {e // 2≤(ed e).card}, if v∈ed e.1 then x e.1 else 0) +
    (∑ e : {e // ed e={v}},x e.1) = _
  rw [← Finset.sum_subtype (Finset.univ.filter (fun e => 2≤(ed e).card))
      (fun e => by simp) (fun e => if v∈ed e then x e else 0)]
  rw [← Finset.sum_subtype (Finset.univ.filter (fun e => ed e={v}))
      (fun e => by simp) x]
  simp only [Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases H : 2≤(ed e).card
  · have H' : ed e≠{v} := by intro Q; simp [Q] at H
    simp [H,H']
  · have hc : (ed e).card=1 := by have := (he e).card_pos; omega
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hc
    by_cases hv : v=a <;> simp_all [eq_comm]

theorem capacity_fractional_part (L : ℝ) (h0 : 0≤L) (b : ℕ) (hb : L≤b) :
    let k := ⌊L⌋₊
    let u := L-(k:ℝ)
    k≤b ∧ 0≤u ∧ u≤1 ∧ L=(k:ℝ)+u := by
  dsimp
  have h₁ := Nat.floor_le h0
  have h₂ := Nat.lt_floor_add_one L
  exact ⟨Nat.floor_le_of_le hb,by linarith,by linarith,by ring⟩

theorem positiveSupport_sum {J : Type} [Fintype J] (w : J→ℝ)
    (hw : ∀ j,0≤w j) (f : J→ℝ) (hf : ∀ j,w j=0→f j=0) :
    (∑ j : { j // 0<w j },f j.1)=∑ j,f j := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter (fun j => 0<w j))
    (fun j => by simp) f, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases H : 0<w j
  · simp [H]
  · simp [H, hf j (le_antisymm (le_of_not_gt H) (hw j))]

theorem AnchorPlacement.refinement_slot_load
    {ed : E→Finset V} {cap : V→ℕ} {x : E→ℝ}
    (A : AnchorPlacement ed cap x) (hx : ∀ e,0≤x e) (v : V) (j : Fin (cap v)) :
    let F := A.fill hx
    let C := F.buildRefinement hx
    (∑ e ∈ Finset.univ.filter (fun e => (⟨v,j⟩ : CapacityClone cap)∈C.cloned e),C.weight e)
      ≤ A.limit v j := by
  classical
  simp only [Finset.sum_filter]
  change (∑ e : (A.fill hx).Piece,
    if (⟨v,j⟩ : CapacityClone cap)∈(A.fill hx).cloned e then (A.fill hx).pieceMass hx e else 0)
      ≤ A.limit v j
  rw [Fintype.sum_sigma]
  simp_rw [(A.fill hx).cloned_slot_mass hx]
  have K := A.proportional_slot_limit hx v j
  rw [incidentEdges,Finset.sum_filter] at K
  apply le_trans _ K
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro e _
  change (if v∈ed e ∧ j∈A.allowed e v then A.proportionalMass e v j else 0) = _
  by_cases hv : v∈ed e <;> simp [hv]

#print axioms capacity_load_split
#print axioms capacity_fractional_part
#print axioms AnchorPlacement.refinement_slot_load
end
end FKS
