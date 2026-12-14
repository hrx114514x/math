import Suite.FKSSamplingCapacityCircleProgram
import Mathlib.Data.List.Sort

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 4000000

def capGridSortFree {S : Type} (free : S→ℕ) (L : List (ℕ×S)) : List (ℕ×S) :=
  L.mergeSort (fun a b=>decide (free b.2≤free a.2))

theorem cap_grid_sorted_free_perm {S : Type} (free : S→ℕ) (L : List (ℕ×S)) :
    (capGridSortFree free L).Perm L :=
  List.mergeSort_perm _ _

theorem cap_grid_sorted_free_desc {S : Type} (free : S→ℕ) (L : List (ℕ×S)) :
    (capGridSortFree free L).Sorted (fun a b=>free b.2≤free a.2) := by
  letI : IsTotal (ℕ×S) (fun a b=>free b.2≤free a.2) := ⟨fun _ _=>le_total _ _⟩
  letI : IsTrans (ℕ×S) (fun a b=>free b.2≤free a.2) := ⟨fun _ _ _ h₁ h₂=>h₂.trans h₁⟩
  exact List.sorted_mergeSort' _ _

theorem cap_grid_prefix_sum_of_list_le {A : Type} (L : List A) (d : A) (w : A→ℕ) (i : ℕ)
    (hi : i≤L.length) :
    capacityTicketPrefix (fun j=>w (L[j]?.getD d)) i=((L.take i).map w).sum := by
  induction i with
  | zero => simp [capacityTicketPrefix]
  | succ i ih =>
    rw [capacity_ticket_prefix_succ,ih (by omega)]
    rw [List.take_succ_eq_append_getElem (by omega),List.map_append,List.sum_append]
    rw [List.getElem?_eq_getElem (by omega)]
    simp

theorem cap_grid_takeWhile_eq_filter_of_sorted {S : Type} (free : S→ℕ) (K : ℕ)
    (L : List (ℕ×S)) (hL : L.Sorted (fun a b=>free b.2≤free a.2)) :
    L.takeWhile (fun a=>decide (K≤free a.2))=L.filter (fun a=>decide (K≤free a.2)) := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    have ⟨hb,hT⟩ := List.pairwise_cons.mp hL
    by_cases h : K≤free b.2
    · simp [List.takeWhile_cons,h,ih hT]
    · have hNo (a : ℕ×S) (ha : a∈L) : ¬K≤free a.2 :=
        fun H=>h (H.trans (hb a ha))
      simp [List.takeWhile_cons,h]
      exact fun a b hab=>lt_of_not_ge (hNo (a,b) hab)

theorem cap_grid_sorted_free_prefix {S : Type} (free : S→ℕ) (K : ℕ)
    (L : List (ℕ×S)) (d : ℕ×S) :
    let T := capGridSortFree free L
    let p (a : ℕ×S) := decide (K≤free a.2)
    let a := (T.takeWhile p).length
    let w (i : ℕ) := (T[i]?.getD d).1
    a≤T.length ∧
      capacityTicketPrefix w T.length=(L.map Prod.fst).sum ∧
      capacityTicketPrefix w a=((L.filter p).map Prod.fst).sum ∧
      ∀ i<a, K≤free (T[i]?.getD d).2 := by
  intro T p a w
  have pT : (T.takeWhile p).IsPrefix T := List.takeWhile_prefix _
  have ha : a≤T.length := pT.length_le
  have hTake : T.take a=T.takeWhile p := by
    exact (List.prefix_iff_eq_take.mp pT).symm
  refine ⟨ha,?_,?_,?_⟩
  · rw [cap_grid_prefix_sum_of_list_le T d Prod.fst _ le_rfl,List.take_length]
    exact ((cap_grid_sorted_free_perm free L).map _).sum_eq
  · rw [cap_grid_prefix_sum_of_list_le T d Prod.fst _ ha,hTake,
      cap_grid_takeWhile_eq_filter_of_sorted free K T (cap_grid_sorted_free_desc free L)]
    exact (((cap_grid_sorted_free_perm free L).filter p).map _).sum_eq
  · intro i hi
    have hTi : i<T.length := hi.trans_le ha
    rw [List.getElem?_eq_getElem hTi]
    have hh : T[i]∈T.take a := by
      have h : i<(T.take a).length := by simp [List.length_take, Nat.min_eq_left ha, hi]
      rw [←List.getElem_take (h:=h)]
      exact List.getElem_mem h
    rw [hTake] at hh
    change K≤free (T[i]).2
    have H : p (T[i])=true := List.mem_takeWhile_imp hh
    exact of_decide_eq_true H

#print axioms cap_grid_sorted_free_prefix
end FKS
