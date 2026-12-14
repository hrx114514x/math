import Suite.FranklV22YZExteriorS5ActualOrientationSum

namespace FranklV22YZExteriorS5ActualOrientationMix
open Finset
open scoped BigOperators
open Classical
variable {U : Type*} [Fintype U]

private theorem all_pairs_off_diagonal (a : U→ℝ) :
    (∑ o,a o)^2-(∑ o,(a o)^2)=
      ∑ o,∑ t,if o≠t then a o*a t else 0 := by
  classical
  rw [pow_two,sum_mul]
  simp_rw [mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro o _
  have R : (∑ t : U,if o=t then a o*a t else 0)=a o*a o := by
    rw [sum_eq_single o]
    · simp
    · intro t _ H
      simp [Ne.symm H]
    · simp
  rw [pow_two,←R,←sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  by_cases H : o=t <;> simp [H]

/-- The actual grouped entropy quadratic is exactly the ordered-pair sum
with equal distinguished bit and unequal full orientations. -/
theorem original_grouped_curvature_cross_sum {n : ℕ}
    (b : Fin n) (x : (Fin n→Fin 2)→ℝ) :
    (∑ l : Fin 2, ((∑ o,if o b=l then x o else 0)^2 -
      ∑ o,(if o b=l then x o else 0)^2)) =
    ∑ z : (Fin n→Fin 2)×(Fin n→Fin 2),
       if z.1 b=z.2 b ∧ z.1≠z.2 then x z.1*x z.2 else 0 := by
  classical
  simp_rw [all_pairs_off_diagonal]
  rw [Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro o _
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  calc
    _ = ∑ l : Fin 2, if o b=l ∧ t b=l ∧ o≠t then x o*x t else 0 := by
      apply sum_congr rfl
      intro l _
      by_cases A : o≠t <;> by_cases B : o b=l <;> by_cases C : t b=l <;> simp [A,B,C]
    _ = _ := ?_
  rw [sum_eq_single (o b)]
  · by_cases H : o b=t b <;> by_cases N : o≠t <;> simp [H,N,eq_comm]
  · intro l _ Q
    simp [Ne.symm Q]
  · simp

/-- In the source two-return experiment, agreeing at one distinguished
slot and differing at all equals being exactly distance one. -/
theorem actual_two_equal_slot_offdiag (b : Fin 2) (z : (Fin 2→Fin 2)×(Fin 2→Fin 2)) :
    z.1 b=z.2 b ∧ z.1≠z.2 ↔ z∈orientationPairs b 1 := by
  fin_cases b
  · exact (by native_decide : ∀ u : (Fin 2→Fin 2)×(Fin 2→Fin 2),
        u.1 0=u.2 0 ∧ u.1≠u.2 ↔ u∈orientationPairs 0 1) z
  · exact (by native_decide : ∀ u : (Fin 2→Fin 2)×(Fin 2→Fin 2),
        u.1 1=u.2 1 ∧ u.1≠u.2 ↔ u∈orientationPairs 1 1) z

theorem actual_three_equal_slot_offdiag (b : Fin 3) (z : (Fin 3→Fin 2)×(Fin 3→Fin 2)) :
    z.1 b=z.2 b ∧ z.1≠z.2 ↔ z∈orientationPairs b 1 ∪ orientationPairs b 2 := by
  fin_cases b
  · exact (by native_decide : ∀ u : (Fin 3→Fin 2)×(Fin 3→Fin 2),
        u.1 0=u.2 0 ∧ u.1≠u.2 ↔ u∈orientationPairs 0 1 ∪ orientationPairs 0 2) z
  · exact (by native_decide : ∀ u : (Fin 3→Fin 2)×(Fin 3→Fin 2),
        u.1 1=u.2 1 ∧ u.1≠u.2 ↔ u∈orientationPairs 1 1 ∪ orientationPairs 1 2) z
  · exact (by native_decide : ∀ u : (Fin 3→Fin 2)×(Fin 3→Fin 2),
        u.1 2=u.2 2 ∧ u.1≠u.2 ↔ u∈orientationPairs 2 1 ∪ orientationPairs 2 2) z

end FranklV22YZExteriorS5ActualOrientationMix
#print axioms FranklV22YZExteriorS5ActualOrientationMix.original_grouped_curvature_cross_sum
#print axioms FranklV22YZExteriorS5ActualOrientationMix.actual_three_equal_slot_offdiag
