import Suite.FranklV22YZExteriorGram

namespace FranklV22YZExteriorDebit
open Finset Real FranklV22ShiftEntropyConcave FranklV22YZExteriorGram
noncomputable section
variable {J : Type*} [Fintype J]

/-- Exact finite-law exterior debit identity and supporting square in
YZ v1 Prop B.3 Step 3, with fully explicit moments. -/
theorem debit_square (x w : J→ℝ) (hx : ∀ i,0≤x i ∧ x i≤1) (hw : ∀ i,0≤w i) :
    2*(∑ i,w i*x i)*(∑ i,w i*h (x i))-
      (∑ i,∑ j,w i*w j*h (x i*x j))≤
    (∑ i,w i*sqrt (2*x i*h (x i)-h ((x i)^2)))^2 := by
  have he : (∑ i,∑ j,w i*w j*D (x i) (x j))=
      2*(∑ i,w i*x i)*(∑ i,w i*h (x i))-
      (∑ i,∑ j,w i*w j*h (x i*x j)) := by
    have hl : (∑ i,∑ j,w i*w j*(x i*h (x j))) =
      (∑ i,w i*x i)*(∑ j,w j*h (x j)) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      exact sum_congr rfl (fun j _ => by ring)
    have hr : (∑ i,∑ j,w i*w j*(x j*h (x i))) =
      (∑ i,w i*h (x i))*(∑ j,w j*x j) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      exact sum_congr rfl (fun j _ => by ring)
    unfold D
    simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
    rw [hl,hr]
    ring
  rw [←he]
  have hbound : (∑ i,∑ j,w i*w j*D (x i) (x j))≤
      ∑ i,∑ j,w i*w j*(sqrt (D (x i) (x i))*sqrt (D (x j) (x j))) := by
    exact sum_le_sum (fun i _ => sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_left (exterior_gram (hx i).1 (hx i).2 (hx j).1 (hx j).2)
         (mul_nonneg (hw i) (hw j))))
  refine hbound.trans_eq ?_
  have ht (i : J) : D (x i) (x i)=2*x i*h (x i)-h ((x i)^2) := by unfold D; rw [pow_two]; ring
  simp_rw [ht]
  rw [pow_two,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  exact sum_congr rfl (fun j _ => by ring)

end
end FranklV22YZExteriorDebit
#print axioms FranklV22YZExteriorDebit.debit_square
