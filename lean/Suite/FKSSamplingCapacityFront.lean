import Suite.FKSSamplingCapacityActualAnchors
import Suite.FKSSamplingCapacitySpecial
import Suite.FKSSamplingCapacityAllocate

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 8500000
set_option linter.unusedSectionVars false

variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V]

def capGridBestHead (x : Fin m→ℕ) (T : Finset (Fin m)) : Option (Fin m) :=
  (capGridSortedEligible x T).head?

theorem cap_grid_best_head_some (x : Fin m→ℕ) (T : Finset (Fin m)) (e : Fin m)
    (h : capGridBestHead x T=some e) :
    e∈T ∧ ∀ f∈T,x f≤x e := by
  have hList := List.head?_eq_some_iff.mp h
  obtain ⟨tail,hT⟩ := hList
  have hm : e∈capGridSortedEligible x T := by rw [hT]; exact List.mem_cons_self
  refine ⟨(cap_grid_sorted_eligible_mem x T e).mp hm,?_⟩
  have hSort := cap_grid_sorted_eligible_desc x T
  rw [hT] at hSort
  intro f hf
  have h := (cap_grid_sorted_eligible_mem x T f).mpr hf
  rw [hT,List.mem_cons] at h
  rcases h with h|h
  · simp [h]
  · exact (List.pairwise_cons.mp hSort).1 f h

theorem cap_grid_best_head_none (x : Fin m→ℕ) (T : Finset (Fin m))
    (h : capGridBestHead x T=none) : T=∅ := by
  have hL : capGridSortedEligible x T=[] := List.head?_eq_none_iff.mp h
  ext e
  constructor
  · intro he
    have HH := (cap_grid_sorted_eligible_mem x T e).mpr he
    simp [hL] at HH
  · intro he
    simp at he

def capGridVertexMass (ed : Fin m→Finset V) (x : Fin m→ℕ) (v : V) : ℕ :=
  ∑ e∈incidentEdges ed v,x e

def capGridWholeSlots (D load : ℕ) : ℕ := (load-1)/D

def capGridSlotCount (D load : ℕ) : ℕ :=
  if load=0 then 0 else capGridWholeSlots D load+1

def capGridSlotLimit (D load j : ℕ) : ℕ :=
  if j=0 then load-capGridWholeSlots D load*D else D

theorem cap_grid_positive_slot_layout (D load : ℕ) (hD : 0<D) (hL : 0<load) :
    let B := capGridWholeSlots D load
    let u := capGridSlotLimit D load 0
    0<u ∧ u≤D ∧ B*D+u=load := by
  let B := capGridWholeSlots D load
  have H := Nat.div_add_mod (load-1) D
  have hR := Nat.mod_lt (load-1) hD
  rw [Nat.mul_comm D] at H
  change B*D+(load-1)%D=load-1 at H
  change 0<load-B*D ∧ load-B*D≤D ∧ B*D+(load-B*D)=load
  omega

theorem cap_grid_slot_count_capacity (D load B : ℕ) (hD : 0<D) (h : load≤B*D) :
    capGridSlotCount D load≤B := by
  by_cases hz : load=0
  · simp [capGridSlotCount,hz]
  · obtain ⟨hU,_,hSum⟩ := cap_grid_positive_slot_layout D load hD (Nat.pos_of_ne_zero hz)
    have hLt : capGridWholeSlots D load*D<B*D := by
      change 0<capGridSlotLimit D load 0 at hU
      change capGridWholeSlots D load*D+capGridSlotLimit D load 0=load at hSum
      omega
    rw [capGridSlotCount,if_neg hz]
    exact Nat.lt_of_mul_lt_mul_right hLt

theorem cap_grid_slot_limit_total (D load : ℕ) (hD : 0<D) :
    capacityTicketPrefix (capGridSlotLimit D load) (capGridSlotCount D load)=load := by
  by_cases h0 : load=0
  · simp [h0,capGridSlotCount,capacityTicketPrefix]
  · let B := capGridWholeSlots D load
    let u := capGridSlotLimit D load 0
    have H : B*D+u=load := (cap_grid_positive_slot_layout D load hD (Nat.pos_of_ne_zero h0)).2.2
    simp only [capGridSlotCount,h0,if_false,capacityTicketPrefix]
    rw [Finset.sum_range_succ']
    have hh : (∑ i∈Finset.range B,capGridSlotLimit D load (i+1))=B*D := by
      simp [capGridSlotLimit,nsmul_eq_mul]
    change (∑ i∈Finset.range B,capGridSlotLimit D load (i+1))+u=load
    rw [hh,H]

def capGridDesignated (anchor : Fin m→V) (v : V) : Finset (Fin m) :=
  Finset.univ.filter (fun e=>anchor e=v)

def capGridPickedSlot (D : ℕ) (ed : Fin m→Finset V) (x : Fin m→ℕ)
    (anchor : Fin m→V) (e : Fin m) (v : V) : Option ℕ :=
  if anchor e=v then
    let T := capGridDesignated anchor v
    let load := capGridVertexMass ed x v
    let B := capGridWholeSlots D load
    let u := capGridSlotLimit D load 0
    (capGridBestHead x T).map (fun h=>capGridSpecialPlace T x D B u h e)
  else none

structure CapGridAnchorCertificate (ed : Fin m→Finset V) (x : Fin m→ℕ)
    (anchor : Fin m→V) : Prop where
  hit : ∀ e,anchor e∈ed e
  budget : ∀ v (T : Finset (Fin m)), (∀ e∈T,anchor e=v)→T.Nonempty→
    ∃ h∈T,(∀ e∈T,x e≤x h) ∧ x h+2*(∑ e∈T.erase h,x e)≤capGridVertexMass ed x v

theorem cap_grid_best_head_budget (ed : Fin m→Finset V) (x : Fin m→ℕ)
    (anchor : Fin m→V) (A : CapGridAnchorCertificate ed x anchor) (v : V)
    (h : Fin m) (H : capGridBestHead x (capGridDesignated anchor v)=some h) :
    h∈capGridDesignated anchor v ∧
    x h+2*(∑ e∈(capGridDesignated anchor v).erase h,x e)≤capGridVertexMass ed x v := by
  let T := capGridDesignated anchor v
  obtain ⟨hm,hmax⟩ := cap_grid_best_head_some x T h H
  obtain ⟨g,hg,gmax,gload⟩ := A.budget v T (fun e he=>(Finset.mem_filter.mp he).2) ⟨h,hm⟩
  have Eq := le_antisymm (gmax h hm) (hmax g hg)
  have HR := Finset.sum_erase_add T x hm
  have GR := Finset.sum_erase_add T x hg
  exact ⟨hm,by change x h+2*(∑ e∈T.erase h,x e)≤_; omega⟩

def capGridAnchoredFromCertified (D : ℕ) (hD : 0<D) (ed : Fin m→Finset V) (x : Fin m→ℕ)
    (hx : ∀ e,0<x e ∧ x e≤D) (anchor : Fin m→V) (A : CapGridAnchorCertificate ed x anchor) :
    CapacityGridAnchored ed (fun v=>capGridSlotCount D (capGridVertexMass ed x v)) := by
  let count (v : V) := capGridSlotCount D (capGridVertexMass ed x v)
  let pick := capGridPickedSlot D ed x anchor
  let limit (v : V) := capGridSlotLimit D (capGridVertexMass ed x v)
  have positive (e : Fin m) (v : V) (h : e∈capGridDesignated anchor v) :
      0<capGridVertexMass ed x v := by
    have hz : anchor e=v := (Finset.mem_filter.mp h).2
    apply (hx e).1.trans_le
    exact Finset.single_le_sum (fun _ _=>Nat.zero_le _) (f:=x)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz ▸ A.hit e⟩)
  have hSpec (v : V) (h : Fin m) (HH : capGridBestHead x (capGridDesignated anchor v)=some h) :
      (∀ e∈capGridDesignated anchor v,
        capGridSpecialPlace (capGridDesignated anchor v) x D
          (capGridWholeSlots D (capGridVertexMass ed x v)) (limit v 0) h e<count v) ∧
      ∀ j<count v,
        capGridRawSlotLoad (capGridDesignated anchor v) x
          (capGridSpecialPlace (capGridDesignated anchor v) x D
            (capGridWholeSlots D (capGridVertexMass ed x v)) (limit v 0) h) j≤limit v j := by
    obtain ⟨hM,hB⟩ := cap_grid_best_head_budget ed x anchor A v h HH
    have hL := positive h v hM
    have hN : count v=capGridWholeSlots D (capGridVertexMass ed x v)+1 :=
      if_neg hL.ne'
    have hLim := cap_grid_positive_slot_layout D (capGridVertexMass ed x v) hD hL
    rw [hN]
    exact cap_grid_special_place_correct _ x D _ _ h hM hD hLim.2.1
      (fun e _=>(hx e).2) (hB.trans_eq hLim.2.2.symm)
  have hPlace (e : Fin m) (v : V) (j : ℕ) (H : pick e v=some j) : j<count v := by
    have he : anchor e=v := by
      by_contra N
      simp [pick,capGridPickedSlot,N] at H
    have hh : e∈capGridDesignated anchor v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
    cases hb : capGridBestHead x (capGridDesignated anchor v) with
    | none => simp [pick,capGridPickedSlot,he,hb] at H
    | some h =>
      have E := Option.some.inj (show some (capGridSpecialPlace (capGridDesignated anchor v) x D
          (capGridWholeSlots D (capGridVertexMass ed x v)) (limit v 0) h e)=some j
        by simpa [pick,capGridPickedSlot,he,hb,limit] using H)
      rw [←E]
      exact (hSpec v h hb).1 e hh
  have hSome (e : Fin m) : (pick e (anchor e)).isSome=true := by
    cases he : capGridBestHead x (capGridDesignated anchor (anchor e)) with
    | none =>
      have hm : e∈capGridDesignated anchor (anchor e) := by simp [capGridDesignated]
      rw [cap_grid_best_head_none _ _ he] at hm
      simp at hm
    | some r => simp [pick,capGridPickedSlot,he]
  let pickN (e : Fin m) : ℕ := (pick e (anchor e)).getD 0
  have hNP (e : Fin m) : pick e (anchor e)=some (pickN e) := by
    have H := hSome e
    cases he : pick e (anchor e) <;> simp [he,pickN] at H ⊢
  let idx (e : Fin m) : Fin (count (anchor e)) := ⟨pickN e,hPlace _ _ _ (hNP e)⟩
  refine {
     scale:=D,scale_pos:=hD,mass:=x,mass_pos:=fun e=>(hx e).1,mass_le:=fun e=>(hx e).2,
     pick:=pick,pick_valid:=hPlace,anchor:=anchor,anchor_mem:=A.hit,anchor_slot:=idx,
     anchor_pick:=hNP,limit:=limit,limit_le:=?_,assigned_fits:=?_,total_fits:=?_}
  · intro v j hj
    by_cases h0 : capGridVertexMass ed x v=0
    · change j<capGridSlotCount D (capGridVertexMass ed x v) at hj
      simp [capGridSlotCount,h0] at hj
    · have H := cap_grid_positive_slot_layout D (capGridVertexMass ed x v) hD (Nat.pos_of_ne_zero h0)
      by_cases h : j=0
      · simpa only [h] using H.2.1
      · simp [limit,capGridSlotLimit,h]
  · intro v j hj
    let T := capGridDesignated anchor v
    have hT : T⊆incidentEdges ed v := by
      intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2 ▸ A.hit e⟩
    cases h : capGridBestHead x T with
    | none =>
      have HE : T=∅ := cap_grid_best_head_none x T h
      have hNo (e : Fin m) : anchor e≠v := by
        intro H
        have HH : e∈T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩
        rw [HE] at HH
        simp at HH
      simp [capGridAssigned,pick,capGridPickedSlot,hNo]
    | some e =>
      have HH (f : Fin m) : (if v∈ed f ∧ pick f v=some j then x f else 0)=
          if f∈T then
            if capGridSpecialPlace T x D (capGridWholeSlots D (capGridVertexMass ed x v)) (limit v 0) e f=j
              then x f else 0 else 0 := by
        by_cases hf : f∈T
        · have ht := (Finset.mem_filter.mp hf).2
          have hev := (Finset.mem_filter.mp (hT hf)).2
          simp [pick,capGridPickedSlot,ht,h,hev,hf,T,limit] at *
        · have ht : anchor f≠v := fun H=>hf (Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩)
          simp [pick,capGridPickedSlot,ht,hf]
      unfold capGridAssigned
      simp only [HH,←Finset.sum_filter]
      rw [show Finset.univ.filter (·∈T)=T by ext; simp]
      simpa only [capGridRawSlotLoad, ←Finset.sum_filter] using (hSpec v e h).2 j hj
  · intro v
    exact (cap_grid_slot_limit_total D (capGridVertexMass ed x v) hD).ge

#print axioms capGridAnchoredFromCertified
end FKS
