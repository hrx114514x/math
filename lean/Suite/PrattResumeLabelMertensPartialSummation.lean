import Suite.PrattResumeLabelMertensReciprocalIntegral

namespace Pratt
open MeasureTheory Set
open scoped Classical BigOperators Interval
noncomputable section
set_option maxHeartbeats 2400000

def prattLabelStepPrefix (P : Finset ℕ) (W : ℕ→ℝ) (t : ℝ) : ℝ :=
  ∑ p∈P,if Real.log (p:ℝ)≤t then W p else 0

/-- Exact partial summation for reciprocal-prime bands, including both
endpoint contributions and the original strict lower endpoint. -/
theorem pratt_label_inverse_log_partial_sum (P : Finset ℕ) (W : ℕ→ℝ) (a b : ℝ)
    (ha : 0<a) (hab : a≤b)
    (hP : ∀ p∈P,1<p ∧ Real.log (p:ℝ)≤b) :
    (∑ p∈P.filter (fun p : ℕ=>a<Real.log (p:ℝ)),W p/Real.log (p:ℝ))=
      prattLabelStepPrefix P W b/b-prattLabelStepPrefix P W a/a+
        (∫ t in a..b,prattLabelStepPrefix P W t*(1/t^2)) := by
  let f (p : ℕ) (t : ℝ) := (Ici (Real.log (p:ℝ))).indicator (fun t=>W p*(1/t^2)) t
  have hIntl : (∫ t in a..b,prattLabelStepPrefix P W t*(1/t^2)) =
      ∑ p∈P,W p*(1/(max a (Real.log (p:ℝ)))-1/b) := by
    have E (t : ℝ) : prattLabelStepPrefix P W t*(1/t^2)=∑ p∈P,f p t := by
      unfold prattLabelStepPrefix
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      by_cases H : Real.log (p:ℝ)≤t
      · rw [if_pos H,show f p t=W p*(1/t^2) from Set.indicator_of_mem H _]
      · rw [if_neg H,show f p t=0 from Set.indicator_of_not_mem H _,zero_mul]
    simp_rw [E]
    rw [intervalIntegral.integral_finset_sum]
    · exact Finset.sum_congr rfl (fun p hp=>pratt_label_integral_inverse_square_step a b _ _ ha hab (hP p hp).2)
    · intro p hp
      have H : ContinuousOn (fun t : ℝ=>W p*(1/t^2)) (uIcc a b) := by
        rw [uIcc_of_le hab]
        exact continuousOn_const.mul (continuousOn_const.div (continuous_pow 2).continuousOn
          (fun t ht=>pow_ne_zero _ (ha.trans_le ht.1).ne'))
      exact intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp H.intervalIntegrable).indicator measurableSet_Ici)
  rw [hIntl,Finset.sum_filter]
  unfold prattLabelStepPrefix
  rw [Finset.sum_div,Finset.sum_div,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [if_pos (hP p hp).2]
  by_cases H : a<Real.log (p:ℝ)
  · rw [if_pos H,if_neg (not_le.mpr H),max_eq_right H.le]
    ring
  · rw [if_neg H,if_pos (le_of_not_gt H),max_eq_left (le_of_not_gt H)]
    ring

#print axioms pratt_label_inverse_log_partial_sum
end
end Pratt
