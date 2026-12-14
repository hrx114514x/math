import Suite.PrattResumeIteratesSeedFirstMomentTelescope

namespace Pratt
open Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 5000000

/-- Finite error accumulation for the actual path telescope: a reciprocal
weighted good band and a reciprocal mass bad band. -/
theorem pratt_seed_companion_weighted_exception_sum
    (U E : Finset ℕ) (w e : ℕ→ℝ) (B K s t : ℝ)
    (hB : 0≤B) (hK : 0≤K) (hs : 0≤s) (ht : 0≤t)
    (hw : ∀ q∈U,0≤w q ∧ w q≤B)
    (hW : ∑ q∈U,w q/(q:ℝ)≤s)
    (hE : ∑ q∈E,1/(q:ℝ)≤t)
    (hG : ∀ q∈U,q∉E → |e q|≤K/(q:ℝ))
    (hBad : ∀ q∈U,q∈E → |e q|≤B/(q:ℝ)) :
    (∑ q∈U,w q*|e q|)≤K*s+B^2*t := by
  have hEach (q : ℕ) (hq : q∈U) :
      w q*|e q|≤K*(w q/(q:ℝ))+(if q∈E then B^2*(1/(q:ℝ)) else 0) := by
    by_cases he : q∈E
    · rw [if_pos he]
      calc
        _ ≤ w q*(B/(q:ℝ)) := mul_le_mul_of_nonneg_left (hBad q hq he) (hw q hq).1
        _ ≤ B*(B/(q:ℝ)) := mul_le_mul_of_nonneg_right (hw q hq).2 (by positivity)
        _ = B^2*(1/(q:ℝ)) := by ring
        _ ≤ _ := le_add_of_nonneg_left (by have := (hw q hq).1; positivity)
    · rw [if_neg he,add_zero]
      exact (mul_le_mul_of_nonneg_left (hG q hq he) (hw q hq).1).trans_eq (by ring)
  apply (Finset.sum_le_sum hEach).trans
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_filter,←Finset.mul_sum]
  apply add_le_add (mul_le_mul_of_nonneg_left hW hK)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg B)
  apply le_trans _ hE
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun q hq=>(Finset.mem_filter.mp hq).2) (fun _ _ _=>by positivity)

#print axioms pratt_seed_companion_weighted_exception_sum
end
end Pratt

