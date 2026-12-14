import Suite.FKSSamplingCapacityCircleSort

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 5000000

def capGridRestoreVertexPieces {S : Type} (free : S→ℕ) (L : List (ℕ×S)) (d : ℕ×S)
    (m : ℕ) (newW : ℕ→ℕ) : List (ℕ×ℕ×Finset ℕ) :=
  let T := capGridSortFree free L
  let w (i : ℕ) := (T[i]?.getD d).1
  (capGridCircleCuts T.length m w newW).sort (·≤·) |>.map (capGridCirclePiece T.length m w newW)

theorem cap_grid_restore_vertex_pieces_correct {S : Type} (free : S→ℕ) (K : ℕ)
    (L : List (ℕ×S)) (d : ℕ×S) (m : ℕ) (newW : ℕ→ℕ)
    (hD : 0<(L.map Prod.fst).sum) (hW : ∀ i<m,newW i≤(L.map Prod.fst).sum)
    (hlow : ∀ a∈L,K≤free a.2)
    (hload : capacityTicketPrefix newW m≤
      K*(L.map Prod.fst).sum+(((L.filter (fun a=>decide (K+1≤free a.2))).map Prod.fst).sum)) :
    let D := (L.map Prod.fst).sum
    let T := capGridSortFree free L
    let P := capGridRestoreVertexPieces free L d m newW
    P.length≤L.length+m ∧
    (∀ p∈P,0<p.1 ∧ p.1≤D ∧ p.2.1<T.length ∧ p.2.2.card≤free (T[p.2.1]?.getD d).2) ∧
    (P.map (fun p=>(p.1:ℚ))).sum=(D:ℚ) ∧
    (∀ i<T.length,(P.map (fun p=>if p.2.1=i then (p.1:ℚ) else 0)).sum=((T[i]?.getD d).1:ℚ)) ∧
    (∀ e<m,(P.map (fun p=>if e∈p.2.2 then (p.1:ℚ) else 0)).sum=(newW e:ℚ)) := by
  classical
  intro D T P
  let w (i : ℕ) := (T[i]?.getD d).1
  let a := (T.takeWhile (fun b=>decide (K+1≤free b.2))).length
  let C := capGridCircleCuts T.length m w newW
  let p := capGridCirclePiece T.length m w newW
  obtain ⟨ha,hT,hH,hh⟩ := cap_grid_sorted_free_prefix free (K+1) L d
  change capacityTicketPrefix w T.length=D at hT
  have hl (i : ℕ) (hi : i<T.length) : K≤free (T[i]?.getD d).2 := by
    rw [List.getElem?_eq_getElem hi]
    exact hlow _ ((cap_grid_sorted_free_perm free L).mem_iff.mp (List.getElem_mem hi))
  have hd' : 0<capacityTicketPrefix w T.length := hT ▸ hD
  have hw' (i : ℕ) (hi : i<m) : newW i≤capacityTicketPrefix w T.length := hT ▸ hW i hi
  have hload' : capacityTicketPrefix newW m≤K*capacityTicketPrefix w T.length+capacityTicketPrefix w a := by
    rw [hT]
    change capacityTicketPrefix w a=_ at hH
    rw [hH]
    exact hload
  obtain ⟨hcard,hfit,hmass,hBase,hNew⟩ :=
    cap_grid_circle_piece_correct T.length m a K w newW (fun i=>free (T[i]?.getD d).2)
      ha hd' hw' hload' hl hh
  have hLen : T.length=L.length := (cap_grid_sorted_free_perm free L).length_eq
  have hMap (f : ℕ×ℕ×Finset ℕ→ℚ) :
      (P.map f).sum=∑ c∈C,f (p c) := by
    change (((C.sort (·≤·)).map p).map f).sum=_
    rw [List.map_map]
    change (Multiset.map (f ∘ p) ((C.sort (·≤·) : List ℕ) : Multiset ℕ)).sum = _
    rw [Finset.sort_eq]
    rfl
  refine ⟨?_,?_,?_,?_,?_⟩
  · change ((C.sort (·≤·)).map p).length≤_
    rw [List.length_map,Finset.length_sort,←hLen]
    exact hcard
  · intro r hr
    change r∈(C.sort (·≤·)).map p at hr
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
    have u := hfit c ((Finset.mem_sort (·≤·)).mp hc)
    simpa only [hT] using u
  · rw [hMap,hmass,hT]
  · intro i hi
    rw [hMap]
    exact hBase i hi
  · intro e he
    rw [hMap]
    exact hNew e he

#print axioms cap_grid_restore_vertex_pieces_correct
end FKS
