import Suite.FKSSamplingCapacityCuts

namespace FKS
open scoped BigOperators
noncomputable section

/-- Every ticket-state on a finite ordered grid is represented at its
last cut. This does not enumerate the potentially huge denominator. -/
theorem capacity_ticket_image_by_cuts {A : Type} [DecidableEq A]
    (D : ℕ) (C : Finset ℕ) (state : ℕ→A) (start : 0∈C) (sub : C⊆Finset.range D)
    (still : ∀ r s,r≤s→s<D→(∀ k∈C,¬(r<k∧k≤s))→state r=state s) :
    (Finset.range D).image state=C.image state := by
  classical
  apply Finset.Subset.antisymm _ (Finset.image_subset_image sub)
  intro z hz
  obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hz
  let last := C.filter (·≤r)
  have L : last.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨start,Nat.zero_le _⟩⟩
  let s := last.max' L
  have S := Finset.mem_filter.mp (last.max'_mem L)
  have miss (k : ℕ) (kc : k∈C) : ¬(s<k∧k≤r) := by
    rintro ⟨SK,KR⟩
    exact (not_le_of_gt SK) (last.le_max' k (Finset.mem_filter.mpr ⟨kc,KR⟩))
  exact Finset.mem_image.mpr ⟨s,S.1,still s r S.2 (Finset.mem_range.mp hr) miss⟩

/-- Combining an existing schedule with the singleton intervals adds
at most one cut per requested label, even when D is enormous. -/
theorem capacity_ticket_support_additive {A : Type} [DecidableEq A]
    (D n : ℕ) (w : ℕ→ℕ) (D0 : 0<D) (wD : ∀ i<n,w i≤D)
    (B : Finset ℕ) (B0 : 0∈B) (BD : B⊆Finset.range D)
    (base : ℕ→A)
    (st : ∀ r s,r≤s→s<D→(∀ k∈B,¬(r<k∧k≤s))→base r=base s) :
    ((Finset.range D).image (fun r=>(base r,capacityTicketDrawing D n w r))).card≤
      B.card+n := by
  classical
  let T := capacityTicketCuts D n w
  let C := B∪T
  have T0 : 0∈T := capacity_ticket_zero_cut D n w
  have TC := capacity_ticket_cuts_card D n w
  change T.card≤n+1 at TC
  have C0 : 0∈C := Finset.mem_union_left _ B0
  have CD : C⊆Finset.range D := Finset.union_subset BD (capacity_ticket_cuts_in_range D n w D0)
  have E := capacity_ticket_image_by_cuts D C
    (fun r=>(base r,capacityTicketDrawing D n w r)) C0 CD (by
      intro r s rs sD N
      change (base r,capacityTicketDrawing D n w r)=(base s,capacityTicketDrawing D n w s)
      rw [st r s rs sD (fun k kB=>N k (Finset.mem_union_left _ kB))]
      rw [capacity_ticket_drawing_cuts D n w r s D0 wD rs sD
        (fun k kT=>N k (Finset.mem_union_right _ kT))])
  rw [E]
  refine Finset.card_image_le.trans ?_
  have pos : 1≤(B∩T).card :=
    Finset.card_pos.mpr ⟨0,Finset.mem_inter.mpr ⟨B0,T0⟩⟩
  have I := Finset.card_union_add_card_inter B T
  change C.card+(B∩T).card=B.card+T.card at I
  omega

#print axioms capacity_ticket_image_by_cuts
#print axioms capacity_ticket_support_additive
end
end FKS
