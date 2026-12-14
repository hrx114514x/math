import Suite.FKSSamplingCapacityMerge
import Suite.FKSSamplingCapacityTicketWidths

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 4500000

/-- The labels actually visited by the first-compatible-pair program,
including the final state. A failed last scan adds no new state. -/
def capGridMergeRoots {m : ℕ} (jobs : Finset (Fin m)) (x : Fin m→ℕ) (D : ℕ) :
    ℕ→(Fin m→Fin m)→List (Fin m→Fin m)
  | 0,l => [l]
  | fuel+1,l =>
    l::(match capGridPickMerge jobs x D l with
    | none => []
    | some (a,b) => capGridMergeRoots jobs x D fuel (capGridMergeLabel l a b))

theorem cap_grid_merge_roots_packing {m : ℕ} (jobs : Finset (Fin m)) (x : Fin m→ℕ) (D k : ℕ)
    (l : Fin m→Fin m) (hpack : CapGridUnitPacking jobs x D l) :
    ∀ l'∈capGridMergeRoots jobs x D k l,CapGridUnitPacking jobs x D l' := by
  induction k generalizing l with
  | zero => simpa [capGridMergeRoots] using hpack
  | succ k ih =>
    intro l' hl
    simp only [capGridMergeRoots,List.mem_cons] at hl
    rcases hl with rfl|hl
    · exact hpack
    · cases h : capGridPickMerge jobs x D l with
      | none => simp [h] at hl
      | some p =>
        rcases p with ⟨a,b⟩
        have H : decide (capGridMergeTest jobs x D l (a,b))=true :=
          List.find?_some (p:=fun p=>decide (capGridMergeTest jobs x D l p)) h
        obtain ⟨ha,hb,hne,hfit⟩ := of_decide_eq_true H
        exact ih _ (cap_grid_merge_correct jobs x D l hpack a b ha hb hne hfit).1 l'
          (by simpa only [h] using hl)

theorem cap_grid_merge_roots_final_mem {m : ℕ} (jobs : Finset (Fin m)) (x : Fin m→ℕ) (D k : ℕ)
    (l : Fin m→Fin m) :
    (capGridMergeRun jobs x D k l).1∈capGridMergeRoots jobs x D k l := by
  induction k generalizing l with
  | zero => simp [capGridMergeRun,capGridMergeRoots]
  | succ k ih =>
    cases h : capGridPickMerge jobs x D l with
    | none => simp [capGridMergeRun,capGridMergeRoots,h]
    | some p =>
      rcases p with ⟨a,b⟩
      simp only [capGridMergeRun,capGridMergeRoots,h,List.mem_cons]
      exact Or.inr (ih (capGridMergeLabel l a b))

theorem cap_grid_occupied_or_zero_bin {m : ℕ} (jobs : Finset (Fin m)) (x : Fin m→ℕ)
    (D : ℕ) (l : Fin m→Fin m) (hpack : CapGridUnitPacking jobs x D l) (b : Fin m) :
    capGridBinLoad jobs x l b≤D := by
  by_cases hb : b∈jobs.image l
  · exact hpack b hb
  · unfold capGridBinLoad
    rw [show jobs.filter (fun e=>l e=b)=∅ from by
      ext e
      constructor
      · intro h
        obtain ⟨he,hh⟩ := Finset.mem_filter.mp h
        exact (hb (Finset.mem_image.mpr ⟨e,he,hh⟩)).elim
      · intro h
        simp at h]
    simp

/-- Covers every bin-sum operand and every candidate addition of the
literal resident merge search, even unsuccessful pair probes. -/
theorem cap_grid_resident_merge_width {m : ℕ} (jobs : Finset (Fin m)) (x : Fin m→ℕ)
    (D : ℕ) (hx : ∀ e∈jobs,x e≤D) :
    ∀ l∈capGridMergeRoots jobs x D jobs.card id,
      (∀ b,Nat.clog 2 (capGridBinLoad jobs x l b)≤Nat.clog 2 D) ∧
      ∀ a b,Nat.clog 2 (capGridBinLoad jobs x l a+capGridBinLoad jobs x l b)≤1+Nat.clog 2 D := by
  have hInit : CapGridUnitPacking jobs x D id := by
    intro b hb
    have hb' : b∈jobs := by simpa using hb
    simpa only [capGridBinLoad,id_eq,Finset.sum_filter,Finset.sum_ite_eq',if_pos hb'] using hx b hb'
  intro l hl
  have H := cap_grid_merge_roots_packing jobs x D jobs.card id hInit l hl
  have h (a : Fin m) := cap_grid_occupied_or_zero_bin jobs x D l H a
  refine ⟨fun b=>Nat.clog_mono_right _ (h b),fun a b=>?_⟩
  have H : capGridBinLoad jobs x l a+capGridBinLoad jobs x l b≤2*D := by
    have ha := h a
    have hb := h b
    omega
  apply (Nat.le_pow_iff_clog_le (by decide : 1<(2:ℕ))).mp
  rw [pow_add,pow_one]
  exact H.trans (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide : 1<(2:ℕ)) D))

#print axioms cap_grid_resident_merge_width
end FKS
