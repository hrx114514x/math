import Suite.FKSSamplingCapacityCutWeights
import Mathlib.Data.Finset.Sort

namespace FKS
open scoped BigOperators

def capGridNextScan (D c : ℕ) : List ℕ→ℕ×ℕ
  | [] => (D,0)
  | j::T =>
    let t := capGridNextScan D c T
    if c<j then (min j t.1,t.2+2) else (t.1,t.2+1)

theorem cap_grid_next_scan_contract (D c : ℕ) (T : List ℕ) :
    let a := capGridNextScan D c T
    a.1≤D ∧ (∀ j∈T,c<j→a.1≤j) ∧
    (a.1=D ∨ a.1∈T ∧ c<a.1) ∧ a.2≤2*T.length := by
  induction T with
  | nil => simp [capGridNextScan]
  | cons j T ih =>
    have ⟨hD,hT,hI,hS⟩ := ih
    by_cases hc : c<j
    · simp only [capGridNextScan,hc,if_true,List.length_cons]
      refine ⟨(min_le_right _ _).trans hD,?_,?_,by omega⟩
      · intro k hk hck
        rcases List.mem_cons.mp hk with rfl|hk
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (hT k hk hck)
      · rcases le_total j (capGridNextScan D c T).1 with h|h
        · rw [min_eq_left h]
          exact Or.inr ⟨List.mem_cons_self,hc⟩
        · rw [min_eq_right h]
          exact hI.imp id (fun H=>⟨List.mem_cons_of_mem _ H.1,H.2⟩)
    · simp only [capGridNextScan,hc,if_false,List.length_cons]
      refine ⟨hD,?_,hI.imp id (fun H=>⟨List.mem_cons_of_mem _ H.1,H.2⟩),by omega⟩
      intro k hk hck
      rcases List.mem_cons.mp hk with rfl|hk
      · exact (hc hck).elim
      · exact hT k hk hck

def capGridNextCharged (D : ℕ) (C : Finset ℕ) (c : ℕ) : ℕ×ℕ :=
  capGridNextScan D c (C.sort (·≤·))

theorem cap_grid_next_charged_correct (D : ℕ) (C : Finset ℕ) (c : ℕ) :
    (capGridNextCharged D C c).1=capacityTicketNext D C c ∧
      (capGridNextCharged D C c).2≤2*C.card := by
  have ⟨hD,hT,hI,hS⟩ := cap_grid_next_scan_contract D c (C.sort (·≤·))
  refine ⟨le_antisymm ?_ ?_,by simpa only [capGridNextCharged,Finset.length_sort] using hS⟩
  · apply Finset.le_min'
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hD
    · obtain ⟨hj,hCJ⟩ := Finset.mem_filter.mp hj
      exact hT j ((Finset.mem_sort (·≤·)).mpr hj) hCJ
  · rcases hI with h|⟨hm,hc⟩
    · change (capGridNextCharged D C c).1=D at h
      rw [h]
      exact capacity_ticket_next_cap D C c
    · exact capacity_ticket_next_le ((Finset.mem_sort (·≤·)).mp hm) hc

#print axioms cap_grid_next_charged_correct
end FKS
