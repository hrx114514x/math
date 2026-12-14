import Suite.FranklV22YZClosedRateCell
namespace FranklV22YZActualExteriorDebit
open Finset Real Set FranklV22YZExteriorGram FranklV22ShiftEntropyConcave
open FranklV22YZBreakpoints FranklV22YZClosedRateCell
open scoped BigOperators
noncomputable def mean {I : Type*} [Fintype I] (w x : I→ℝ) := ∑ i,w i*x i
noncomputable def ent {I : Type*} [Fintype I] (w x : I→ℝ) := ∑ i,w i*h (x i)
noncomputable def unionEnt {I : Type*} [Fintype I] (w x : I→ℝ) := ∑ i,∑ j,w i*w j*h (x i*x j)
noncomputable def debit {I : Type*} [Fintype I] (w x : I→ℝ) :=
  2*mean w x*ent w x-unionEnt w x
theorem actual_debit_kernel {I : Type*} [Fintype I] (w x : I→ℝ) :
    debit w x = ∑ i,∑ j,w i*w j*D (x i) (x j) := by
  unfold debit mean ent unionEnt D
  have A : (∑ i,w i*x i)*(∑ i,w i*h (x i)) =
      ∑ i,∑ j,w i*w j*(x i*h (x j)) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  have B : (∑ i,w i*x i)*(∑ i,w i*h (x i)) =
      ∑ i,∑ j,w i*w j*(x j*h (x i)) := by
    rw [A,sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  simp_rw [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  linarith only [A,B]
theorem actual_debit_upper {I : Type*} [Fintype I] (w x : I→ℝ)
    (hw : ∀ i,0≤w i) (hx : ∀ i,x i∈Icc (0:ℝ) 1) :
    debit w x≤(∑ i,w i*f (x i))^2 := by
  rw [actual_debit_kernel]
  calc
    _ ≤ ∑ i,∑ j,w i*w j*(f (x i)*f (x j)) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw i) (hw j))
      simp only [f_eq]
      exact exterior_gram (hx i).1 (hx i).2 (hx j).1 (hx j).2
    _ = _ := by
      rw [pow_two,sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
theorem actual_debit_le_box_chord {I : Type*} [Fintype I] (w x : I→ℝ) (l r : ℝ)
    (hw : ∀ i,0≤w i) (hx : ∀ i,x i∈Icc (0:ℝ) 1)
    (hl : l≤∑ i,w i*f (x i)) (hr : (∑ i,w i*f (x i))≤r) :
    debit w x≤(l+r)*(∑ i,w i*f (x i))-l*r := by
  refine (actual_debit_upper w x hw hx).trans ?_
  nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]
#print axioms actual_debit_le_box_chord
end FranklV22YZActualExteriorDebit
