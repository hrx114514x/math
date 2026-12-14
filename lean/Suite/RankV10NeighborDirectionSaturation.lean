import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

namespace PPTRank
open scoped BigOperators
set_option maxHeartbeats 1800000

/-- If the complete angle sum attains the number of occupied
directions times the line capacity, every line is weight-saturated
and every positive-weight neighbor on it attains norm one.
This is the finite equality propagation step of the source. -/
theorem neighbor_direction_sum_saturation
    {G : Type*} [Fintype G] {J : G → Type*} [∀ i, Fintype (J i)]
    (m : ℝ) (w a : ∀ g, J g → ℝ)
    (hw : ∀ g j, 0<w g j) (ha : ∀ g j, a g j≤1)
    (hm : ∀ g, (∑ j, w g j)≤m)
    (hT : (∑ g, ∑ j, w g j*a g j) = (Fintype.card G:ℝ)*m) :
    (∀ g, (∑ j, w g j)=m) ∧ (∀ g j, a g j=1) := by
  classical
  have h1 (g : G) : (∑ j, w g j*a g j)≤ ∑ j, w g j := by
    apply Finset.sum_le_sum
    intro j _
    exact (mul_le_mul_of_nonneg_left (ha g j) (hw g j).le).trans_eq (mul_one _)
  have h2 (g : G) : (∑ j, w g j*a g j)≤m := (h1 g).trans (hm g)
  have htot : (∑ g, ∑ j, w g j*a g j) = ∑ _g : G, m := by
    rw [hT]
    simp
  have hAt (g : G) : (∑ j, w g j*a g j)=m :=
    (Finset.sum_eq_sum_iff_of_le (fun g _ => h2 g)).mp htot g (Finset.mem_univ _)
  have hW (g : G) : (∑ j, w g j)=m := le_antisymm (hm g) ((hAt g ▸ h1 g))
  refine ⟨hW,?_⟩
  intro g j
  have he : (∑ j, w g j*a g j) = ∑ j, w g j := (hAt g).trans (hW g).symm
  have he' := (Finset.sum_eq_sum_iff_of_le (fun j _ =>
    (mul_le_mul_of_nonneg_left (ha g j) (hw g j).le).trans_eq (mul_one _))).mp he j (Finset.mem_univ _)
  exact mul_left_cancel₀ (ne_of_gt (hw g j)) (he'.trans (mul_one _).symm)

#print axioms neighbor_direction_sum_saturation
end PPTRank
