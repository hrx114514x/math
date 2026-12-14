import Suite.FKSSamplingCapacityTickets

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 1500000

/-- Length of overlap of two half-open integer intervals. A feasible
integer grid allocation preserves the original denominator, because
only additions, comparisons, and truncated subtraction are used. -/
def capGridIntersect (a b c d : ℕ) : ℕ :=
  min b d - max a c

theorem cap_grid_intersect_symm (a b c d : ℕ) :
    capGridIntersect a b c d=capGridIntersect c d a b := by
  simp [capGridIntersect,min_comm,max_comm]

private theorem cap_grid_intersect_diff (a b c d : ℕ) (ha : a≤b) (hc : c≤d) :
    capGridIntersect a b c d=(min b d-min a d)-(min b c-min a c) := by
  unfold capGridIntersect
  omega

private theorem cap_grid_prefix_telescoping (f : ℕ→ℕ) (hf : Monotone f) (n : ℕ) :
    (∑ i∈Finset.range n,(f (i+1)-f i))=f n-f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    change f n-f 0+(f (n+1)-f n)=f (n+1)-f 0
    have H : f 0≤f n := hf (Nat.zero_le n)
    have H' : f n≤f (n+1) := hf (Nat.le_succ n)
    omega

theorem cap_grid_intersect_row (w : ℕ→ℕ) (n a b : ℕ) (hab : a≤b) :
    (∑ j∈Finset.range n,capGridIntersect a b
      (capacityTicketPrefix w j) (capacityTicketPrefix w (j+1)))=
        min b (capacityTicketPrefix w n)-min a (capacityTicketPrefix w n) := by
  let F := fun j=>min b (capacityTicketPrefix w j)-min a (capacityTicketPrefix w j)
  have hF : Monotone F := by
    intro i j hij
    have H := capacity_ticket_prefix_mono w hij
    dsimp only [F]
    omega
  rw [Finset.sum_congr rfl (fun j _=>cap_grid_intersect_diff a b _ _ hab
    (capacity_ticket_prefix_mono w (Nat.le_succ _)))]
  change (∑ j∈Finset.range n,(F (j+1)-F j))=F n
  rw [cap_grid_prefix_telescoping F hF n]
  simp [F,capacityTicketPrefix]

def capGridResidualFill (job res : ℕ→ℕ) (i j : ℕ) : ℕ :=
  capGridIntersect (capacityTicketPrefix job i) (capacityTicketPrefix job (i+1))
    (capacityTicketPrefix res j) (capacityTicketPrefix res (j+1))

theorem cap_grid_residual_fill_row (job res : ℕ→ℕ) (n k i : ℕ) (hi : i<k)
    (fit : capacityTicketPrefix job k≤capacityTicketPrefix res n) :
    (∑ j∈Finset.range n,capGridResidualFill job res i j)=job i := by
  have h₁ := capacity_ticket_prefix_mono job (Nat.le_succ i)
  have h₂ := (capacity_ticket_prefix_mono job (show i+1≤k by omega)).trans fit
  unfold capGridResidualFill
  rw [cap_grid_intersect_row res n _ _ h₁,min_eq_left h₂,min_eq_left (h₁.trans h₂),
    capacity_ticket_prefix_succ]
  omega

theorem cap_grid_residual_fill_column (job res : ℕ→ℕ) (k j : ℕ) :
    (∑ i∈Finset.range k,capGridResidualFill job res i j)≤res j := by
  have h₁ := capacity_ticket_prefix_mono res (Nat.le_succ j)
  have H : (∑ i∈Finset.range k,capGridResidualFill job res i j)=
    ∑ i∈Finset.range k,capGridIntersect (capacityTicketPrefix res j)
      (capacityTicketPrefix res (j+1)) (capacityTicketPrefix job i) (capacityTicketPrefix job (i+1)) :=
    Finset.sum_congr rfl (fun _ _=>cap_grid_intersect_symm _ _ _ _)
  rw [H,cap_grid_intersect_row job k _ _ h₁,capacity_ticket_prefix_succ]
  omega

theorem cap_grid_residual_fill_entry_bound (job res : ℕ→ℕ) (i j B : ℕ)
    (h : res j≤B) : capGridResidualFill job res i j≤B := by
  apply le_trans _ h
  unfold capGridResidualFill capGridIntersect
  rw [capacity_ticket_prefix_succ res j]
  omega

#print axioms cap_grid_residual_fill_row
#print axioms cap_grid_residual_fill_column
#print axioms cap_grid_residual_fill_entry_bound
end FKS
