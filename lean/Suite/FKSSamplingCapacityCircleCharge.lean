import Suite.FKSSamplingCapacityCircleProgram

namespace FKS
open scoped BigOperators
set_option maxHeartbeats 3500000

/-- The authored circle model counts exact Nat scalar arithmetic and
membership comparisons; finite deck-table queries are unit cost. -/
def capGridCircleDistanceCharged (D a r : ℕ) : ℕ×ℕ :=
  let u := a%D
  if u≤r then (r-u,3) else (D-(u-r),4)

theorem cap_grid_circle_distance_charge (D a r : ℕ) :
    let out := capGridCircleDistanceCharged D a r
    out.1=capGridCircleDistance D a r ∧ out.2≤4 := by
  unfold capGridCircleDistanceCharged capGridCircleDistance
  by_cases H : a%D≤r <;> simp [H]

def capGridCirclePrefixCharged (w : ℕ→ℕ) : ℕ→ℕ×ℕ
  | 0=>(0,0)
  | n+1=>let P := capGridCirclePrefixCharged w n; (P.1+w n,P.2+2)

theorem cap_grid_circle_prefix_charge (w : ℕ→ℕ) (n : ℕ) :
    let P := capGridCirclePrefixCharged w n
    P.1=capacityTicketPrefix w n ∧ P.2=2*n := by
  induction n with
  | zero => simp [capGridCirclePrefixCharged,capacityTicketPrefix]
  | succ n ih =>
    change (capGridCirclePrefixCharged w n).1=capacityTicketPrefix w n ∧
      (capGridCirclePrefixCharged w n).2=2*n at ih
    change (capGridCirclePrefixCharged w n).1+w n=capacityTicketPrefix w (n+1) ∧
      (capGridCirclePrefixCharged w n).2+2=2*(n+1)
    rw [ih.1,ih.2,capacity_ticket_prefix_succ]
    omega

def capGridCircleFilterCharged (D n : ℕ) (w : ℕ→ℕ) (r : ℕ) : Finset ℕ×ℕ :=
  let pre (i : ℕ) := capGridCirclePrefixCharged w i
  let dist (i : ℕ) := capGridCircleDistanceCharged D (pre i).1 r
  ((Finset.range n).filter (fun i=>(dist i).1<w i),
    ∑ i∈Finset.range n,((pre i).2+(dist i).2+2))

theorem cap_grid_circle_filter_charge (D n : ℕ) (w : ℕ→ℕ) (r : ℕ) :
    let out := capGridCircleFilterCharged D n w r
    out.1=capGridCircleDrawing D n w r ∧ out.2≤n*(2*n+6) := by
  constructor
  · unfold capGridCircleFilterCharged capGridCircleDrawing
    simp only [(cap_grid_circle_prefix_charge w _).1,(cap_grid_circle_distance_charge D _ r).1]
  · change (∑ i∈Finset.range n,((capGridCirclePrefixCharged w i).2+
      (capGridCircleDistanceCharged D (capGridCirclePrefixCharged w i).1 r).2+2))≤_
    calc
      _ ≤ ∑ _∈Finset.range n,(2*n+6) := by
        apply Finset.sum_le_sum
        intro i hi
        have H := Finset.mem_range.mp hi
        have hA := (cap_grid_circle_prefix_charge w i).2
        have hB := (cap_grid_circle_distance_charge D (capGridCirclePrefixCharged w i).1 r).2
        change (capGridCirclePrefixCharged w i).2+
          (capGridCircleDistanceCharged D (capGridCirclePrefixCharged w i).1 r).2+2≤2*n+6
        omega
      _ = _ := by simp [nsmul_eq_mul]

theorem cap_grid_circle_all_drawing_charge (D n m : ℕ) (baseW newW : ℕ→ℕ)
    (a K : ℕ) (free : ℕ→ℕ) (an : a≤n) (D0 : 0<capacityTicketPrefix baseW n)
    (hD : D=capacityTicketPrefix baseW n) (wD : ∀ i<m,newW i≤D)
    (load : capacityTicketPrefix newW m≤K*D+capacityTicketPrefix baseW a)
    (low : ∀ i<n,K≤free i) (high : ∀ i<a,K+1≤free i) :
    let C := capGridCircleCuts n m baseW newW
    ∑ r∈C,(capGridCircleFilterCharged D m newW r).2≤(n+m)*(m*(2*m+6)) := by
  obtain ⟨hCard,_,_,_,_⟩ := cap_grid_circle_piece_correct n m a K baseW newW free an D0
    (hD ▸ wD) (hD ▸ load) low high
  calc
    _ ≤ ∑ r∈capGridCircleCuts n m baseW newW,m*(2*m+6) :=
      Finset.sum_le_sum (fun r _=>(cap_grid_circle_filter_charge D m newW r).2)
    _ = (capGridCircleCuts n m baseW newW).card*(m*(2*m+6)) := by simp [nsmul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hCard

#print axioms cap_grid_circle_all_drawing_charge
end FKS
