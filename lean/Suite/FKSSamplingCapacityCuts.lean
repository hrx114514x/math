import Suite.FKSSamplingCapacityTickets

namespace FKS
open scoped BigOperators

theorem capacity_ticket_arc_two_pieces (D a n r : ℕ)
    (D0 : 0<D) (nD : n≤D) (rD : r<D) :
    r∈capacityTicketArc D a n ↔
      (a%D≤r ∧ r<a%D+n) ∨ r+D<a%D+n := by
  have AR : a%D<D := Nat.mod_lt a D0
  have red (k : ℕ) : (a+k)%D=(a%D+k)%D := by
    calc
      _=(a%D+k%D)%D := Nat.add_mod _ _ _
      _=_ := by
        symm
        rw [Nat.add_mod, Nat.mod_mod]
  constructor
  · intro H
    obtain ⟨z,Hz,hr⟩:=Finset.mem_image.mp H
    have ⟨A,B⟩:=Finset.mem_Ico.mp Hz
    let k := z-a
    have zk : a+k=z := Nat.add_sub_of_le A
    have kn : k<n := by omega
    rw [←zk,red] at hr
    by_cases F : a%D+k<D
    · rw [Nat.mod_eq_of_lt F] at hr
      exact Or.inl ⟨by omega,by omega⟩
    · have U : a%D+k-D<D := by omega
      rw [Nat.mod_eq_sub_mod (le_of_not_gt F),Nat.mod_eq_of_lt U] at hr
      exact Or.inr (by omega)
  · intro H
    rcases H with ⟨R,L⟩|L
    · let k:=r-a%D
      have E : a%D+k=r := by omega
      have kn : k<n := by omega
      apply Finset.mem_image.mpr
      refine ⟨a+k,Finset.mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
      rw [red,E,Nat.mod_eq_of_lt rD]
    · let k:=r+D-a%D
      have E : a%D+k=r+D := by omega
      have kn : k<n := by omega
      apply Finset.mem_image.mpr
      refine ⟨a+k,Finset.mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
      rw [red,E,Nat.add_mod, Nat.mod_self,add_zero,Nat.mod_mod,Nat.mod_eq_of_lt rD]

/-- A circular interval changes its indicator only at its two reduced
endpoints. The right endpoint is excluded unless the arc wraps. -/
theorem capacity_ticket_arc_unchanged (D a n r s : ℕ)
    (D0 : 0<D) (nD : n≤D) (rs : r≤s) (sD : s<D)
    (HA : ¬(r<a%D ∧ a%D≤s)) (HB : ¬(r<(a+n)%D ∧ (a+n)%D≤s)) :
    r∈capacityTicketArc D a n ↔ s∈capacityTicketArc D a n := by
  rw [capacity_ticket_arc_two_pieces D a n r D0 nD (rs.trans_lt sD),
    capacity_ticket_arc_two_pieces D a n s D0 nD sD]
  have W : (a+n)%D=(a%D+n)%D := by
    calc
      _=(a%D+n%D)%D := Nat.add_mod _ _ _
      _=_ := by symm; rw [Nat.add_mod,Nat.mod_mod]
  rw [W] at HB
  have A : a%D<D := Nat.mod_lt _ D0
  by_cases h : a%D+n<D
  · rw [Nat.mod_eq_of_lt h] at HB
    omega
  · have Z : a%D+n-D<D := by omega
    rw [Nat.mod_eq_sub_mod (le_of_not_gt h),Nat.mod_eq_of_lt Z] at HB
    omega

def capacityTicketCuts (D n : ℕ) (w : ℕ→ℕ) : Finset ℕ :=
  (Finset.range (n+1)).image (fun i=>capacityTicketPrefix w i%D)

theorem capacity_ticket_cuts_card (D n : ℕ) (w : ℕ→ℕ) :
    (capacityTicketCuts D n w).card≤n+1 := by
  unfold capacityTicketCuts
  exact Finset.card_image_le.trans_eq (Finset.card_range _)

theorem capacity_ticket_cuts_in_range (D n : ℕ) (w : ℕ→ℕ) (D0 : 0<D) :
    capacityTicketCuts D n w ⊆ Finset.range D := by
  intro k hk
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hk
  exact Finset.mem_range.mpr (Nat.mod_lt _ D0)

theorem capacity_ticket_zero_cut (D n : ℕ) (w : ℕ→ℕ) :
    0∈capacityTicketCuts D n w :=
  Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _),by simp [capacityTicketPrefix]⟩

theorem capacity_ticket_drawing_cuts (D n : ℕ) (w : ℕ→ℕ) (r s : ℕ)
    (D0 : 0<D) (wD : ∀ i<n,w i≤D) (rs : r≤s) (sD : s<D)
    (N : ∀ k∈capacityTicketCuts D n w,¬(r<k ∧ k≤s)) :
    capacityTicketDrawing D n w r=capacityTicketDrawing D n w s := by
  ext i
  simp only [capacityTicketDrawing,Finset.mem_filter,Finset.mem_range]
  by_cases hi : i<n
  · simp only [hi,true_and]
    apply capacity_ticket_arc_unchanged D _ _ r s D0 (wD i hi) rs sD
    · exact N _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩)
    · rw [←capacity_ticket_prefix_succ]
      exact N _ (Finset.mem_image.mpr ⟨i+1,Finset.mem_range.mpr (by omega),rfl⟩)
  · simp [hi]

#print axioms capacity_ticket_arc_unchanged
#print axioms capacity_ticket_drawing_cuts
end FKS
