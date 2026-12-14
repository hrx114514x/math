import Mathlib.Tactic

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000
variable {E G : Type*} [DecidableEq G]

/-- Exact total product weight of ordered selections whose group labels
    are all distinct, computed by deleting the chosen group at each step. -/
def distinctGroupMoment (w : E→ℝ) (g : E→G) : ℕ→Finset E→ℝ
  | 0,_ => 1
  | k+1,S => ∑ x∈S,w x*distinctGroupMoment w g k (S.filter (fun y => g y ≠ g x))

/-- The selected-path moment is bounded below when each old frontier is
    a small mass group. The bound is for ordered distinct-ancestor samples;
    no independence or deletion probability is assumed. -/
theorem distinctGroupMoment_lower (w : E→ℝ) (g : E→G) (S : Finset E) (k : ℕ)
    (δ C : ℝ) (hδ : 0≤δ) (hC : 0≤C) (hw : ∀ x∈S,0≤w x)
    (hGroup : ∀ a, (∑ y∈S.filter (fun y => g y=a),w y)≤C)
    (hMass : δ+(k:ℝ)*C≤∑ x∈S,w x) :
    δ^k ≤ distinctGroupMoment w g k S := by
  induction k generalizing S with
  | zero => simp [distinctGroupMoment]
  | succ k ih =>
    rw [distinctGroupMoment,pow_succ]
    have hsub (x : E) : (S.filter (fun y => g y≠g x))⊆S := Finset.filter_subset _ _
    have hS (x : E) : δ+(k:ℝ)*C ≤ ∑ y∈S.filter (fun y => g y≠g x),w y := by
      have H := Finset.sum_filter_add_sum_filter_not S (fun y => g y=g x) w
      push_cast at hMass
      nlinarith only [H,hGroup (g x),hMass]
    have hG (x : E) (a : G) :
        (∑ y∈(S.filter (fun y => g y≠g x)).filter (fun y => g y=a),w y)≤C := by
      apply le_trans _ (hGroup a)
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun y hy => Finset.mem_filter.mpr ⟨hsub x (Finset.mem_filter.mp hy).1,(Finset.mem_filter.mp hy).2⟩)
        (fun y hy _ => hw y (Finset.mem_filter.mp hy).1)
    have hMass' : δ≤∑ x∈S,w x := (le_add_of_nonneg_right (mul_nonneg (by positivity) hC)).trans hMass
    calc
      _ ≤ (∑ x∈S,w x)*δ^k := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hMass' (pow_nonneg hδ _)
      _ = ∑ x∈S,w x*δ^k := Finset.sum_mul _ _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro x hx
        exact mul_le_mul_of_nonneg_left (ih _ (fun y hy => hw y (hsub x hy)) (hG x) (hS x)) (hw x hx)

#print axioms distinctGroupMoment_lower
end
end Pratt
