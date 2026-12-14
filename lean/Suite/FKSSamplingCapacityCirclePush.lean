import Suite.FKSSamplingCapacityCircleList

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 5000000

theorem cap_grid_circle_push_events {Q : Type} (L : List Q) (n : ℕ)
    (idx : Q→ℕ) (w : Q→ℚ) (H : ∀ q∈L,idx q<n)
    (p : ℕ→Prop) [DecidablePred p] :
    (L.map (fun q=>if p (idx q) then w q else 0)).sum=
      ∑ i∈Finset.range n, if p i then (L.map (fun q=>if idx q=i then w q else 0)).sum else 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have hidx : idx a∈Finset.range n := Finset.mem_range.mpr (H a List.mem_cons_self)
    have ha : (if p (idx a) then w a else 0)=
        ∑ i∈Finset.range n,if p i then (if idx a=i then w a else 0) else 0 := by
      rw [Finset.sum_eq_single_of_mem (idx a) hidx]
      · simp
      · intro i hi hne
        simp [Ne.symm hne]
    simp only [List.map_cons,List.sum_cons]
    conv_rhs =>
      enter [2, i]
      rw [show (if p i then
        (if idx a=i then w a else 0)+(List.map (fun q=>if idx q=i then w q else 0) L).sum
        else 0)=
        (if p i then (if idx a=i then w a else 0) else 0)+
        (if p i then (List.map (fun q=>if idx q=i then w q else 0) L).sum else 0) by split <;> simp_all]
    rw [Finset.sum_add_distrib,←ha,←ih (fun q hq=>H q (List.mem_cons_of_mem _ hq))]

theorem cap_grid_sum_list_indices {Q : Type} (L : List Q) (d : Q) (g : Q→ℚ) :
    (∑ i∈Finset.range L.length,g (L[i]?.getD d))=(L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.length_cons,Finset.sum_range_succ']
    simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,List.map_cons,List.sum_cons]
    rw [ih,add_comm]

def capGridRestoreVertexStates {S : Type} (free : S→ℕ) (L : List (ℕ×S)) (d : ℕ×S)
    (m : ℕ) (newW : ℕ→ℕ) : List (ℕ×S×Finset ℕ) :=
  let T := capGridSortFree free L
  (capGridRestoreVertexPieces free L d m newW).map (fun p=>
    (p.1,(T[p.2.1]?.getD d).2,p.2.2))

theorem cap_grid_restore_vertex_states_correct {S : Type} (free : S→ℕ) (K : ℕ)
    (L : List (ℕ×S)) (d : ℕ×S) (m : ℕ) (newW : ℕ→ℕ)
    (hD : 0<(L.map Prod.fst).sum) (hW : ∀ i<m,newW i≤(L.map Prod.fst).sum)
    (hlow : ∀ a∈L,K≤free a.2)
    (hload : capacityTicketPrefix newW m≤
      K*(L.map Prod.fst).sum+(((L.filter (fun a=>decide (K+1≤free a.2))).map Prod.fst).sum)) :
    let P := capGridRestoreVertexStates free L d m newW
    P.length≤L.length+m ∧
    (∀ q∈P,0<q.1 ∧ q.1≤(L.map Prod.fst).sum ∧ q.2.2.card≤free q.2.1 ∧ ∃ a∈L,a.2=q.2.1) ∧
    (∀ f : S→Bool,
      (P.map (fun a=>if f a.2.1 then (a.1:ℚ) else 0)).sum=
        (L.map (fun a=>if f a.2 then (a.1:ℚ) else 0)).sum) ∧
    ∀ i<m, (P.map (fun a=>if i∈a.2.2 then (a.1:ℚ) else 0)).sum=(newW i:ℚ) := by
  classical
  let T := capGridSortFree free L
  let Q := capGridRestoreVertexPieces free L d m newW
  obtain ⟨hLen,hFit,_,hBase,hNew⟩ :=
    cap_grid_restore_vertex_pieces_correct free K L d m newW hD hW hlow hload
  refine ⟨by simpa [capGridRestoreVertexStates] using hLen,?_,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    obtain ⟨h1,h2,h3,h4⟩ := hFit q hq
    refine ⟨h1,h2,h4,?_⟩
    change q.2.1<T.length at h3
    rw [List.getElem?_eq_getElem h3]
    exact ⟨T[q.2.1],(cap_grid_sorted_free_perm free L).mem_iff.mp (List.getElem_mem h3),rfl⟩
  · intro f
    simp only [capGridRestoreVertexStates,List.map_map,Function.comp_def]
    rw [cap_grid_circle_push_events Q T.length (fun q=>q.2.1) (fun q=>(q.1:ℚ))
      (fun q hq=>(hFit q hq).2.2.1) (fun i=>f (T[i]?.getD d).2=true)]
    have hs : (∑ i∈Finset.range T.length, if f (T[i]?.getD d).2=true then
          (Q.map (fun q=>if q.2.1=i then (q.1:ℚ) else 0)).sum else 0)=
        ∑ i∈Finset.range T.length, if f (T[i]?.getD d).2=true then ((T[i]?.getD d).1:ℚ) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hBase i (Finset.mem_range.mp hi)]
    rw [hs,cap_grid_sum_list_indices T d (fun a=>if f a.2=true then (a.1:ℚ) else 0)]
    exact ((cap_grid_sorted_free_perm free L).map _).sum_eq
  · intro i hi
    simpa only [capGridRestoreVertexStates,List.map_map,Function.comp_def] using hNew i hi

#print axioms cap_grid_restore_vertex_states_correct
end FKS
