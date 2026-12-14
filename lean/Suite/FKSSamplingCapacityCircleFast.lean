import Suite.FKSSamplingCapacityCircleStep

namespace FKS
open scoped BigOperators

def capGridCircleDistance (D a r : ℕ) : ℕ :=
  if a%D≤r then r-a%D else D-(a%D-r)

theorem cap_grid_circle_distance_spec (D a r : ℕ) (hD : 0<D) (hr : r<D) :
    let d := capGridCircleDistance D a r
    d<D ∧ (a+d)%D=r := by
  have ha := Nat.mod_lt a hD
  change capGridCircleDistance D a r<D ∧ (a+capGridCircleDistance D a r)%D=r
  by_cases h : a%D≤r
  · rw [capGridCircleDistance,if_pos h]
    constructor
    · omega
    · rw [Nat.add_mod]
      rw [Nat.mod_eq_of_lt (show r-a%D<D by omega)]
      rw [show a%D+(r-a%D)=r by omega, Nat.mod_eq_of_lt hr]
  · rw [capGridCircleDistance,if_neg h]
    constructor
    · omega
    · rw [Nat.add_mod]
      rw [Nat.mod_eq_of_lt (show D-(a%D-r)<D by omega)]
      rw [show a%D+(D-(a%D-r))=r+D by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

theorem cap_grid_circle_fast_mem (D a n r : ℕ) (hD : 0<D) (hr : r<D) (hn : n≤D) :
    r∈capacityTicketArc D a n ↔ capGridCircleDistance D a r<n := by
  have hd := cap_grid_circle_distance_spec D a r hD hr
  let d := capGridCircleDistance D a r
  change d<D ∧ (a+d)%D=r at hd
  constructor
  · intro h
    obtain ⟨z,hz,hzr⟩ := Finset.mem_image.mp h
    have hz' := Finset.mem_Ico.mp hz
    have hzM : z∈(Finset.Ico a (a+D) : Set ℕ) := Finset.mem_Ico.mpr ⟨hz'.1, by omega⟩
    have hdM : a+d∈(Finset.Ico a (a+D) : Set ℕ) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hi := capacity_ticket_arc_inj D a D le_rfl hzM hdM (hzr.trans hd.2.symm)
    change d<n
    omega
  · intro h
    apply Finset.mem_image.mpr
    exact ⟨a+d, Finset.mem_Ico.mpr ⟨by omega, by change d<n at h; omega⟩,hd.2⟩

def capGridCircleDrawing (D n : ℕ) (w : ℕ→ℕ) (r : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun i=>capGridCircleDistance D (capacityTicketPrefix w i) r < w i)

theorem cap_grid_circle_drawing_eq (D n : ℕ) (w : ℕ→ℕ) (r : ℕ) (hD : 0<D) (hr : r<D)
    (h : ∀ i<n,w i≤D) : capGridCircleDrawing D n w r = capacityTicketDrawing D n w r := by
  ext i
  simp only [capGridCircleDrawing,capacityTicketDrawing,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨hi,hd⟩
    exact ⟨hi,(cap_grid_circle_fast_mem D _ _ r hD hr (h i hi)).mpr hd⟩
  · rintro ⟨hi,hd⟩
    exact ⟨hi,(cap_grid_circle_fast_mem D _ _ r hD hr (h i hi)).mp hd⟩

#print axioms cap_grid_circle_drawing_eq
end FKS
