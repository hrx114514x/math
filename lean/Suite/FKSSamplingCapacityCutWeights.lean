import Suite.FKSSamplingCapacityCutSupport

namespace FKS
open scoped BigOperators
noncomputable section

def capacityTicketNext (D : ℕ) (C : Finset ℕ) (c : ℕ) : ℕ :=
  (insert D (C.filter (c<·))).min' (Finset.insert_nonempty _ _)

theorem capacity_ticket_next_le {D : ℕ} {C : Finset ℕ} {c k : ℕ}
    (km : k∈C) (ck : c<k) : capacityTicketNext D C c≤k := by
  exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨km,ck⟩))

theorem capacity_ticket_next_cap (D : ℕ) (C : Finset ℕ) (c : ℕ) :
    capacityTicketNext D C c≤D :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

theorem capacity_ticket_next_strict {D : ℕ} {C : Finset ℕ} {c : ℕ}
    (h : c<D) : c<capacityTicketNext D C c := by
  have m := (insert D (C.filter (c<·))).min'_mem (Finset.insert_nonempty _ _)
  rcases Finset.mem_insert.mp m with e|s
  · -- The sentinel ends the last cell.
    change capacityTicketNext D C c=D at e
    exact e.symm ▸ h
  · exact (Finset.mem_filter.mp s).2

def capacityTicketCell (D : ℕ) (C : Finset ℕ) (c : ℕ) : Finset ℕ :=
  Finset.Ico c (capacityTicketNext D C c)

theorem capacity_ticket_cells_partition (D : ℕ) (C : Finset ℕ)
    (zero : 0∈C) :
    C.biUnion (capacityTicketCell D C)=Finset.range D := by
  classical
  ext r
  constructor
  · intro h
    obtain ⟨c,_,cr⟩:=Finset.mem_biUnion.mp h
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp cr).2.trans_le (capacity_ticket_next_cap D C c))
  · intro h
    let F := C.filter (·≤r)
    have N : F.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨zero,Nat.zero_le _⟩⟩
    let c := F.max' N
    have M := Finset.mem_filter.mp (F.max'_mem N)
    refine Finset.mem_biUnion.mpr ⟨c,M.1,Finset.mem_Ico.mpr ⟨M.2,?_⟩⟩
    have hh := (insert D (C.filter (c<·))).min'_mem (Finset.insert_nonempty _ _)
    change capacityTicketNext D C c ∈ insert D (C.filter (c<·)) at hh
    rcases Finset.mem_insert.mp hh with E|K
    · exact E.symm ▸ Finset.mem_range.mp h
    · by_contra! T
      have K' := Finset.mem_filter.mp K
      have Kc : capacityTicketNext D C c≤c :=
        F.le_max' _ (Finset.mem_filter.mpr ⟨K'.1,T⟩)
      exact (not_le_of_gt K'.2) Kc

theorem capacity_ticket_cells_disjoint (D : ℕ) (C : Finset ℕ)
    {i j : ℕ} (hi : i∈C) (hj : j∈C) (ne : i≠j) :
    Disjoint (capacityTicketCell D C i) (capacityTicketCell D C j) := by
  refine Finset.disjoint_left.mpr fun r ri rj=>?_
  have I := Finset.mem_Ico.mp ri
  have J := Finset.mem_Ico.mp rj
  rcases lt_or_gt_of_ne ne with ij|ji
  · exact (not_le_of_gt I.2) ((capacity_ticket_next_le hj ij).trans J.1)
  · exact (not_le_of_gt J.2) ((capacity_ticket_next_le hi ji).trans I.1)

/-- Exact O(number of cuts) compressed rational ticket weights; the
fragment mass is one integer difference divided by the same D. -/
theorem capacity_ticket_weighted_by_cut {A : Type} (D : ℕ) (C : Finset ℕ) (state : ℕ→A)
    (zero : 0∈C) (cap : C⊆Finset.range D)
    (still : ∀ r s,r≤s→s<D→(∀ k∈C,¬(r<k∧k≤s))→state r=state s)
    (f : A→ℚ) :
    (∑ r∈Finset.range D,f (state r)) =
      ∑ c∈C,((capacityTicketNext D C c-c:ℕ):ℚ)*f (state c) := by
  classical
  calc
    _=∑ c∈C,∑ r∈capacityTicketCell D C c,f (state r) := by
      rw [←capacity_ticket_cells_partition D C zero,Finset.sum_biUnion]
      intro i hi j hj ne
      exact capacity_ticket_cells_disjoint D C hi hj ne
    _=_ := by
      apply Finset.sum_congr rfl
      intro c cC
      have same (r : ℕ) (h : r∈capacityTicketCell D C c) : state r=state c := by
        have M := Finset.mem_Ico.mp h
        symm
        apply still c r M.1 (M.2.trans_le (capacity_ticket_next_cap D C c))
        rintro k kc ⟨A,B⟩
        exact (not_le_of_gt M.2) ((capacity_ticket_next_le kc A).trans B)
      calc
        _=∑ r∈capacityTicketCell D C c,f (state c) :=
          Finset.sum_congr rfl (fun r hr=>congrArg f (same r hr))
        _=_ := by simp [capacityTicketCell,nsmul_eq_mul]

#print axioms capacity_ticket_weighted_by_cut
end
end FKS
