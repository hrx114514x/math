import Suite.FKSSamplingCapacityCircleCharge
import Suite.FKSSamplingCapacityRationalGrid
import Suite.FKSSamplingCapacityCutCharge

namespace FKS
open scoped BigOperators

theorem cap_grid_prefix_le_mul (w : ℕ→ℕ) (n D : ℕ) (h : ∀ i<n,w i≤D) :
    capacityTicketPrefix w n≤n*D := by
  unfold capacityTicketPrefix
  calc
    _ ≤ ∑ _∈Finset.range n,D := Finset.sum_le_sum (fun i hi=>h i (Finset.mem_range.mp hi))
    _ = _ := by simp [nsmul_eq_mul]

theorem cap_grid_clog_mul_budget (x n D : ℕ) (h : x≤n*D) :
    Nat.clog 2 x≤Nat.clog 2 n+Nat.clog 2 D := by
  apply (Nat.le_pow_iff_clog_le (by decide : 1<(2:ℕ))).mp
  rw [pow_add]
  exact h.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1<(2:ℕ)) _)
    (Nat.le_pow_clog (by decide : 1<(2:ℕ)) _))

theorem cap_grid_prefix_clog_width (w : ℕ→ℕ) (n D i : ℕ) (hi : i≤n) (h : ∀ i<n,w i≤D) :
    Nat.clog 2 (capGridCirclePrefixCharged w i).1≤Nat.clog 2 n+Nat.clog 2 D := by
  rw [(cap_grid_circle_prefix_charge w i).1]
  exact cap_grid_clog_mul_budget _ _ _
    ((cap_grid_prefix_le_mul w i D (fun j hj=>h j (hj.trans_le hi))).trans (Nat.mul_le_mul_right _ hi))

theorem cap_grid_distance_and_prefix_width (w : ℕ→ℕ) (n D r i : ℕ)
    (hD : 0<D) (hr : r<D) (hi : i≤n) (h : ∀ i<n,w i≤D) :
    Nat.clog 2 (capGridCirclePrefixCharged w i).1≤Nat.clog 2 n+Nat.clog 2 D ∧
    Nat.clog 2 (capGridCircleDistanceCharged D (capGridCirclePrefixCharged w i).1 r).1≤Nat.clog 2 D := by
  have Hd := (cap_grid_circle_distance_spec D (capGridCirclePrefixCharged w i).1 r hD hr).1
  refine ⟨cap_grid_prefix_clog_width w n D i hi h,?_⟩
  rw [(cap_grid_circle_distance_charge D (capGridCirclePrefixCharged w i).1 r).1]
  exact Nat.clog_mono_right _ Hd.le

#print axioms cap_grid_distance_and_prefix_width
end FKS
