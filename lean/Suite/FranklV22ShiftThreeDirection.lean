import Suite.FranklV22ShiftKernel

namespace FranklV22ShiftThreeDirection
open Finset
noncomputable section
variable {J : Type*} [Fintype J] [DecidableEq J]

def direction (i j k : J) (u v w : ℝ) : J→ℝ :=
  Pi.single i u + Pi.single j v + Pi.single k w

theorem direction_sum (i j k : J) (u v w : ℝ) :
    ∑ l,direction i j k u v w l = u+v+w := by
  simp [direction, Pi.add_apply, sum_add_distrib, Pi.single_apply]

theorem direction_moment (i j k : J) (u v w : ℝ) (x : J→ℝ) :
    ∑ l,direction i j k u v w l*x l = u*x i+v*x j+w*x k := by
  simp [direction, Pi.add_apply,add_mul,sum_add_distrib,Pi.single_apply,ite_mul]

theorem direction_zero (i j k : J) (u v w : ℝ) {l : J}
    (hi : l≠i) (hj : l≠j) (hk : l≠k) : direction i j k u v w l=0 := by
  simp [direction,Pi.single_apply,hi,hj,hk]

/-- Three positive-mass indices always admit a nonzero direction preserving
normalization and mean, even when two of the forecast nodes coincide. -/
theorem exists_null_direction (x : J→ℝ) {i j k : J}
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    ∃ d : J→ℝ, d≠0 ∧ (∑ l,d l)=0 ∧ (∑ l,d l*x l)=0 ∧
      ∀ l, l≠i → l≠j → l≠k → d l=0 := by
  by_cases h : x i=x j
  · refine ⟨direction i j k 1 (-1) 0,?_,?_,?_,fun _ => direction_zero _ _ _ _ _ _⟩
    · intro hzero
      have he := congr_fun hzero i
      simp [direction,Pi.single_apply,hij,hik] at he
    · rw [direction_sum]; norm_num
    · rw [direction_moment,h]; ring
  · refine ⟨direction i j k (x j-x k) (x k-x i) (x i-x j),?_,?_,?_,
      fun _ => direction_zero _ _ _ _ _ _⟩
    · intro hzero
      have he := congr_fun hzero k
      have hh : x i-x j=0 := by simpa [direction,Pi.single_apply,hik.symm,hjk.symm] using he
      exact h (sub_eq_zero.mp hh)
    · rw [direction_sum]; ring
    · rw [direction_moment]; ring
end
end FranklV22ShiftThreeDirection
#print axioms FranklV22ShiftThreeDirection.exists_null_direction
