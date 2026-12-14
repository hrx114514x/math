import Suite.FranklV10MaskedFinite

namespace FranklV10MaskedLossOrder
open Finset Real FranklV10MaskedConstants
noncomputable section

/-- The smooth soft-cutoff penalty is never larger than the original
hard-cutoff charge for the same finite posterior cell. -/
theorem smooth_loss_le_hard {a b x : ℝ} (ha : a≤1) (hb : 0≤b) (hb' : b<1)
    (hx : x≤1) :
    log 2*(b*max (a-x) 0/(1-b*x))≤(if x<a then log 2 else 0) := by
  by_cases hxa : x<a
  · rw [if_pos hxa,max_eq_left (sub_nonneg.mpr hxa.le)]
    have hbx : b*x<1 := (mul_le_of_le_one_right hb hx).trans_lt hb'
    have hba : b*a≤1 := (mul_le_of_le_one_right hb ha).trans hb'.le
    have hfrac : b*(a-x)/(1-b*x)≤1 := (div_le_one (sub_pos.mpr hbx)).mpr (by
      rw [mul_sub]; linarith)
    exact (mul_le_mul_of_nonneg_left hfrac (log_nonneg (by norm_num))).trans_eq (mul_one _)
  · simp [hxa,max_eq_right (sub_nonpos.mpr (le_of_not_gt hxa))]

theorem weighted_smooth_loss_le_hard {J : Type*} (T : Finset J) (P x : J→ℝ)
    {a b : ℝ} (ha : a≤1) (hb : 0≤b) (hb' : b<1) (hP : ∀ j∈T,0≤P j)
    (hx₀ : ∀ j∈T,0≤x j) (hx₁ : ∀ j∈T,x j≤1) :
    (∑ j∈T,P j*x j*(log 2*(b*max (a-x j) 0/(1-b*x j))))≤
      (∑ j∈T,P j*x j*(if x j<a then log 2 else 0)) :=
  sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (smooth_loss_le_hard ha hb hb' (hx₁ j hj))
    (mul_nonneg (hP j hj) (hx₀ j hj)))

end
end FranklV10MaskedLossOrder
#print axioms FranklV10MaskedLossOrder.weighted_smooth_loss_le_hard
