import Suite.FKSSamplingCapacityFront

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false

variable {m : ℕ} {V : Type} [Fintype V] [LinearOrder V]

def capGridChooseEligible (T : Finset V) (h : 2≤T.card) (i : Fin 2) : V :=
  (T.sort (·≤·)).get ⟨i.val,by rw [Finset.length_sort]; exact i.isLt.trans_le h⟩

theorem cap_grid_choose_eligible_mem (T : Finset V) (h : 2≤T.card) (i : Fin 2) :
    capGridChooseEligible T h i∈T :=
  (Finset.mem_sort (·≤·)).mp (List.get_mem _ _)

theorem cap_grid_choose_eligible_inj (T : Finset V) (h : 2≤T.card) :
    Function.Injective (capGridChooseEligible T h) := by
  intro i j H
  have hh := (Finset.sort_nodup (·≤·) T).get_inj_iff.mp H
  exact Fin.ext (congrArg (fun k : Fin (T.sort (·≤·)).length=>k.val) hh)

def capGridActualAnchors (ed : Fin m→Finset V) (h : ∀ e,2≤(ed e).card) (x : Fin m→ℕ) :
    Option (Fin m→V) :=
  capGridSelectAnchors x (fun e=>capGridChooseEligible (ed e) (h e) 0)
    (fun e=>capGridChooseEligible (ed e) (h e) 1)

theorem cap_grid_actual_anchor_certified (ed : Fin m→Finset V) (h : ∀ e,2≤(ed e).card)
    (x : Fin m→ℕ) :
    ∃ anchor, capGridActualAnchors ed h x=some anchor ∧ CapGridAnchorCertificate ed x anchor := by
  let a := fun e=>capGridChooseEligible (ed e) (h e) 0
  let b := fun e=>capGridChooseEligible (ed e) (h e) 1
  have hne (e : Fin m) : a e≠b e := fun H=> by
    have := cap_grid_choose_eligible_inj (ed e) (h e) H
    omega
  obtain ⟨anchor,hout,hh,hb⟩ := cap_grid_select_anchors_correct ed x a b hne
    (fun e=>cap_grid_choose_eligible_mem _ _ _) (fun e=>cap_grid_choose_eligible_mem _ _ _)
  exact ⟨anchor,hout,⟨hh,hb⟩⟩

def capGridActualCertifiedFront (ed : Fin m→Finset V) (h : ∀ e,2≤(ed e).card)
    (D : ℕ) (hD : 0<D) (x : Fin m→ℕ) (hx : ∀ e,0<x e ∧ x e≤D) :
    Option (CapacityGridAnchored ed (fun v=>capGridSlotCount D (capGridVertexMass ed x v))) :=
  (capGridActualAnchors ed h x).pmap
    (fun a ha=>capGridAnchoredFromCertified D hD ed x hx a ha) (by
      intro a ha
      obtain ⟨a',hA,hCert⟩ := cap_grid_actual_anchor_certified ed h x
      have H : a'=a := Option.some.inj (hA.symm.trans (by simpa using ha))
      exact H ▸ hCert)

theorem cap_grid_actual_certified_front_correct
    (ed : Fin m→Finset V) (h : ∀ e,2≤(ed e).card)
    (D : ℕ) (hD : 0<D) (x : Fin m→ℕ) (hx : ∀ e,0<x e ∧ x e≤D)
    (cap : V→ℕ) (hcap : ∀ v, capGridVertexMass ed x v≤cap v*D) :
    ∃ B, capGridActualCertifiedFront ed h D hD x hx=some B ∧
      B.scale=D ∧ B.mass=x ∧
      (∀ v,capGridSlotCount D (capGridVertexMass ed x v)≤cap v) ∧
      (∀ v,capGridSlotCount D (capGridVertexMass ed x v)≤m) := by
  obtain ⟨a,ha,cert⟩ := cap_grid_actual_anchor_certified ed h x
  refine ⟨capGridAnchoredFromCertified D hD ed x hx a cert,?_,rfl,rfl,?_,?_⟩
  · simp [capGridActualCertifiedFront,ha]
  · intro v
    exact cap_grid_slot_count_capacity _ _ _ hD (hcap v)
  · intro v
    apply cap_grid_slot_count_capacity _ _ _ hD
    unfold capGridVertexMass
    calc
      ∑ e∈incidentEdges ed v,x e ≤ ∑ e∈(Finset.univ : Finset (Fin m)),x e :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>Nat.zero_le _)
      _ ≤ ∑ e∈(Finset.univ : Finset (Fin m)),D := Finset.sum_le_sum (fun e _=>(hx e).2)
      _ = m*D := by simp

#print axioms capGridActualCertifiedFront
#print axioms cap_grid_actual_certified_front_correct
end FKS
