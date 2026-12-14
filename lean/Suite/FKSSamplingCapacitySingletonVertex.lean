import Suite.FKSSamplingCapacityCirclePush
import Suite.FKSGroupCapacityDegree

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {E V : Type} [DecidableEq E] [DecidableEq V]

def capGridTicketMass (L : List (ℕ×Finset E)) : ℕ := (L.map Prod.fst).sum

def capGridTicketEvent (L : List (ℕ×Finset E)) (f : Finset E→Bool) : ℚ :=
  (L.map (fun a=>if f a.2 then (a.1:ℚ) else 0)).sum

def capGridPickedSingletons (labels : List E) (J : Finset ℕ) : Finset E :=
  J.biUnion (fun i=>(labels[i]?).elim ∅ (fun e=>{e}))

theorem cap_grid_mem_picked_singletons (labels : List E) (J : Finset ℕ) (e : E) :
    e∈capGridPickedSingletons labels J ↔ ∃ i∈J,labels[i]?=some e := by
  simp only [capGridPickedSingletons,Finset.mem_biUnion]
  apply exists_congr
  intro i
  cases h : labels[i]? <;> simp [h,eq_comm]

theorem cap_grid_picked_singletons_card (labels : List E) (J : Finset ℕ) :
    (capGridPickedSingletons labels J).card≤J.card := by
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ i∈J,1 := Finset.sum_le_sum (fun i _=>by cases labels[i]? <;> simp)
    _ = _ := by simp

theorem cap_grid_single_label_exact (labels : List E) (hn : labels.Nodup)
    (J : Finset ℕ) (i : ℕ) (hi : i<labels.length) :
    labels[i]∈capGridPickedSingletons labels J ↔ i∈J := by
  rw [cap_grid_mem_picked_singletons]
  constructor
  · rintro ⟨j,hj,h⟩
    obtain ⟨hj',h'⟩ := List.getElem?_eq_some_iff.mp h
    have H := hn.getElem_inj_iff.mp h'
    rwa [←H]
  · intro h
    exact ⟨i,h,List.getElem?_eq_getElem hi⟩

def capGridFree (ed : E→Finset V) (cap : V→ℕ) (v : V) (S : Finset E) : ℕ :=
  cap v-projectedDegree ed S v

def capGridSingletonVertex (ed : E→Finset V) (cap : V→ℕ) (v : V)
    (labels : List E) (w : E→ℕ) (L : List (ℕ×Finset E)) : List (ℕ×Finset E) :=
  let newW (i : ℕ) := (labels[i]?).elim 0 w
  (capGridRestoreVertexStates (capGridFree ed cap v) L (0,∅) labels.length newW).map (fun q=>
    (q.1,q.2.1∪capGridPickedSingletons labels q.2.2))

theorem cap_grid_singleton_vertex_correct (ed : E→Finset V) (cap : V→ℕ) (v : V)
    (labels : List E) (hNd : labels.Nodup) (hL : ∀ e∈labels,ed e={v})
    (w : E→ℕ) (L : List (ℕ×Finset E)) (K : ℕ)
    (hD : 0<capGridTicketMass L)
    (hw : ∀ e∈labels,w e≤capGridTicketMass L)
    (hCap : ∀ a∈L,CapacityMatching ed cap a.2)
    (hAbsent : ∀ a∈L,∀ e∈labels,e∉a.2)
    (hLow : ∀ a∈L,K≤capGridFree ed cap v a.2)
    (hLoad : (labels.map w).sum≤K*capGridTicketMass L+
      ((L.filter (fun a=>decide (K+1≤capGridFree ed cap v a.2))).map Prod.fst).sum) :
    let P := capGridSingletonVertex ed cap v labels w L
    P.length≤L.length+labels.length ∧
    capGridTicketMass P=capGridTicketMass L ∧
    (∀ a∈P,0<a.1 ∧ a.1≤capGridTicketMass L ∧ CapacityMatching ed cap a.2) ∧
    (∀ f : Finset E→Bool,
      (∀ T U, (∀ e∈U,e∈labels)→f (T∪U)=f T)→capGridTicketEvent P f=capGridTicketEvent L f) ∧
    (∀ e∈labels,capGridTicketEvent P (fun T=>decide (e∈T))=(w e:ℚ)) ∧
    ∀ a∈P,∃ b∈L,∃ U, (∀ e∈U,e∈labels) ∧ a.2=b.2∪U := by
  classical
  intro P
  let newW (i : ℕ) := (labels[i]?).elim 0 w
  let free := capGridFree ed cap v
  let Q := capGridRestoreVertexStates free L (0,∅) labels.length newW
  have hW (i : ℕ) (hi : i<labels.length) : newW i≤capGridTicketMass L := by
    simpa only [newW,List.getElem?_eq_getElem hi,Option.elim_some] using hw _ (List.getElem_mem hi)
  have hLW (xs : List E) :
        capacityTicketPrefix (fun i=>(xs[i]?).elim 0 w) xs.length=(xs.map w).sum := by
    induction xs with
    | nil => simp [capacityTicketPrefix]
    | cons a list ih =>
      unfold capacityTicketPrefix
      rw [List.length_cons,Finset.sum_range_succ']
      simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.elim_some,List.map_cons,List.sum_cons]
      change _ + w a = _
      rw [show (∑ i∈Finset.range list.length,(list[i]?).elim 0 w)=(list.map w).sum from ih]
      exact Nat.add_comm _ _
  have hLoadW : capacityTicketPrefix newW labels.length=(labels.map w).sum := hLW labels
  obtain ⟨hh,hFit,hOld,hNew⟩ :=
    cap_grid_restore_vertex_states_correct free K L (0,∅) labels.length newW hD hW hLow (hLoadW.symm ▸ hLoad)
  have hMem (J : Finset ℕ) (e : E) (he : e∈capGridPickedSingletons labels J) : e∈labels :=
    let ⟨_,_,h⟩ := (cap_grid_mem_picked_singletons labels J e).mp he
    List.mem_of_getElem? h
  have hEvent (f : Finset E→Bool)
      (H : ∀ T U, (∀ e∈U,e∈labels)→f (T∪U)=f T) :
      capGridTicketEvent P f=capGridTicketEvent L f := by
    unfold capGridTicketEvent
    change (((Q.map (fun q=>(q.1,q.2.1∪capGridPickedSingletons labels q.2.2))).map
      (fun a=>if f a.2 then (a.1:ℚ) else 0)).sum)=_
    simp only [List.map_map,Function.comp_def,H _ _ (fun e h=>hMem _ e h)]
    exact hOld f
  refine ⟨by simpa [P,capGridSingletonVertex] using hh,?_,?_,hEvent,?_,?_⟩
  · have H := hEvent (fun _=>true) (by simp)
    simp only [capGridTicketEvent,if_true] at H
    unfold capGridTicketMass
    have HH : ((P.map Prod.fst).sum:ℚ)=((L.map Prod.fst).sum:ℚ) := by
      simpa only [Nat.cast_list_sum,List.map_map,Function.comp_def] using H
    exact_mod_cast HH
  · intro a ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
    obtain ⟨h1,h2,h3,b,hb,hB⟩ := hFit q hq
    refine ⟨h1,h2,?_⟩
    have hBase := hCap b hb
    intro u
    have Hbase := hBase u
    change projectedDegree ed (q.2.1∪capGridPickedSingletons labels q.2.2) u≤cap u
    by_cases h : u=v
    · subst u
      have hOldCap : projectedDegree ed q.2.1 v≤cap v := hB ▸ Hbase
      have hAdd : projectedDegree ed (capGridPickedSingletons labels q.2.2) v≤free q.2.1 :=
        ((Finset.card_filter_le _ _).trans (cap_grid_picked_singletons_card labels _)).trans h3
      have H := Finset.card_union_le (q.2.1.filter (v∈ed ·))
        ((capGridPickedSingletons labels q.2.2).filter (v∈ed ·))
      unfold projectedDegree at *
      rw [Finset.filter_union]
      unfold free capGridFree projectedDegree at hAdd
      exact H.trans (by omega)
    · have Hempty : (capGridPickedSingletons labels q.2.2).filter (u∈ed ·)=∅ := by
        ext e
        constructor
        · intro he
          obtain ⟨hm,hv⟩ := Finset.mem_filter.mp he
          rw [hL _ (hMem _ _ hm),Finset.mem_singleton] at hv
          exact (h hv).elim
        · intro he; simp at he
      unfold projectedDegree
      rw [Finset.filter_union,Hempty,Finset.union_empty,←hB]
      exact Hbase
  · intro e he
    obtain ⟨i,hi,hie⟩ := List.getElem_of_mem he
    have hHit : ∀ q∈Q, e∈q.2.1∪capGridPickedSingletons labels q.2.2 ↔ i∈q.2.2 := by
      intro q hq
      obtain ⟨_,_,_,b,hb,hB⟩ := hFit q hq
      rw [Finset.mem_union,or_iff_right (hB ▸ hAbsent b hb e he),←hie]
      exact cap_grid_single_label_exact labels hNd _ i hi
    unfold capGridTicketEvent
    change (((Q.map (fun q=>(q.1,q.2.1∪capGridPickedSingletons labels q.2.2))).map
      (fun a=>if decide (e∈a.2) then (a.1:ℚ) else 0)).sum)=_
    simp only [List.map_map,Function.comp_def,decide_eq_true_eq]
    have HE : Q.map (fun q=>if e∈q.2.1∪capGridPickedSingletons labels q.2.2 then (q.1:ℚ) else 0)=
        Q.map (fun q=>if i∈q.2.2 then (q.1:ℚ) else 0) :=
      List.map_congr_left (fun q hq=>by simp [hHit q hq])
    rw [HE]
    have hh := hNew i hi
    simpa only [newW,List.getElem?_eq_getElem hi,Option.elim_some,hie] using hh

  · intro a ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,_,b,hb,hB⟩ := hFit q hq
    exact ⟨b,hb,capGridPickedSingletons labels q.2.2,(fun e h=>hMem _ e h),by simp [hB]⟩

#print axioms cap_grid_singleton_vertex_correct
end FKS
