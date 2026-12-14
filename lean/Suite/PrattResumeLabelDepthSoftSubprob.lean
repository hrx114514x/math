import Suite.PrattResumeLabelDepthOrderedSamplingWeight
namespace Pratt
open scoped Classical
noncomputable section

theorem pratt_label_finite_soft_subprob_error {α β : Type*}
    (P : Finset α) (T : α → Finset β) (w : α → β → ℝ) (s F : α → β → ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hP : 0 < P.card)
    (hw : ∀ a ∈ P, ∀ b ∈ T a, 0 ≤ w a b)
    (hT : ∀ a ∈ P, (∑ b ∈ T a, w a b) ≤ 1)
    (hs : ∀ a ∈ P, ∀ b ∈ T a, 0 ≤ s a b ∧ s a b ≤ 1)
    (hF : ∀ a ∈ P, ∀ b ∈ T a, |F a b| ≤ C) :
    |(∑ a ∈ P, ∑ b ∈ T a, w a b * F a b) / (P.card : ℝ) -
      (∑ a ∈ P, ∑ b ∈ T a, w a b * s a b * F a b) / (P.card : ℝ)| ≤
      C * (1 - (∑ a ∈ P, ∑ b ∈ T a, w a b * s a b) / (P.card : ℝ)) := by
  have hN : (0:ℝ) < P.card := by exact_mod_cast hP
  rw [← sub_div, abs_div, abs_of_pos hN]
  have he :
      (∑ a ∈ P, ∑ b ∈ T a, w a b * F a b) -
      (∑ a ∈ P, ∑ b ∈ T a, w a b * s a b * F a b) =
      ∑ a ∈ P, ∑ b ∈ T a, w a b * (1 - s a b) * F a b := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun b _ => by ring)
  rw [he]
  apply (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hN.le).trans
  have hu :
      (∑ a ∈ P, |∑ b ∈ T a, w a b * (1 - s a b) * F a b|) ≤
      ∑ a ∈ P, C * (1 - ∑ b ∈ T a, w a b * s a b) := by
    apply Finset.sum_le_sum
    intro a ha
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have h := Finset.sum_le_sum (s := T a) (fun b hb => show
        |w a b * (1 - s a b) * F a b| ≤ w a b * (1 - s a b) * C from by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (hw a ha b hb) (sub_nonneg.mpr (hs a ha b hb).2))]
      exact mul_le_mul_of_nonneg_left (hF a ha b hb)
        (mul_nonneg (hw a ha b hb) (sub_nonneg.mpr (hs a ha b hb).2)))
    apply h.trans
    have hInner :
        (∑ b ∈ T a, w a b * (1 - s a b) * C) =
        C * ((∑ b ∈ T a, w a b) - (∑ b ∈ T a,w a b * s a b)) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ←Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun b _ => by ring)
    rw [hInner]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hT a ha) _) hC
  apply (div_le_div_of_nonneg_right hu hN.le).trans_eq
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  field_simp [hN.ne'] <;> ring

#print axioms pratt_label_finite_soft_subprob_error
end
end Pratt
