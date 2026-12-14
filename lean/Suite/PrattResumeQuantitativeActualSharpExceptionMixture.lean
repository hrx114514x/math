import Suite.PrattV40QuantitativeCountableWindow

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 1700000

/-- Sharp row mixture for the actual smooth-history process:
the full-prefix exceptional mass pays only the gap (1-gamma),
not one unit. The bad predicate may depend on all overlapping
tested windows of the prefix, without any independence premise. -/
theorem actual_history_sharp_exception_mixture {P : Finset ℕ}
    (hP : ∀ p∈P,p.Prime) (m k : ℕ) (b : Pratt.PrattFKLState P)
    (Bad : SmoothHistory P hP k b→Prop)
    (E : ∀ x : SmoothHistory P hP k b,
      SmoothHistory P hP m (smoothHistoryEndpoint hP k b x) → Prop)
    (γ β : ℝ≥0∞) (hγ : γ≤1)
    (hBad : (∑' x : SmoothHistory P hP k b,
      if Bad x then smoothHistoryWeight hP k b x else 0)≤β)
    (hGood : ∀ x, ¬Bad x →
      (∑' y : SmoothHistory P hP m (smoothHistoryEndpoint hP k b x),
        if E x y then smoothHistoryWeight hP m (smoothHistoryEndpoint hP k b x) y else 0)≤γ) :
    (∑' t : SmoothHistory P hP (m+k) b,
      let z:=splitSmoothHistory hP m k b t
      if E z.1 z.2 then smoothHistoryWeight hP (m+k) b t else 0)≤γ+(1-γ)*β := by
  rw [actual_history_split_indicator]
  let w := smoothHistoryWeight hP k b
  let v (x : SmoothHistory P hP k b) := if Bad x then w x else 0
  have F (x : SmoothHistory P hP k b) :
      (∑' y : SmoothHistory P hP m (smoothHistoryEndpoint hP k b x),
        if E x y then smoothHistoryWeight hP m (smoothHistoryEndpoint hP k b x) y else 0)
        ≤ γ+(if Bad x then 1-γ else 0) := by
    by_cases B : Bad x
    · rw [if_pos B,add_tsub_cancel_of_le hγ]
      rw [←smoothHistoryLaw_total P hP m (smoothHistoryEndpoint hP k b x)]
      exact ENNReal.tsum_le_tsum (fun y=>by split <;> simp)
    · simpa only [if_neg B,add_zero] using hGood x B
  calc
    _ ≤ ∑' x : SmoothHistory P hP k b,(w x*γ+(1-γ)*v x) := by
      apply ENNReal.tsum_le_tsum
      intro x
      have R := mul_le_mul_left' (F x) (w x)
      by_cases B : Bad x
      · simpa only [if_pos B,v,mul_add,mul_comm (w x) (1-γ)] using R
      · simpa only [if_neg B,v,mul_zero,add_zero] using R
    _ = γ+(1-γ)*(∑' x : SmoothHistory P hP k b,v x) := by
      rw [ENNReal.tsum_add,ENNReal.tsum_mul_right,ENNReal.tsum_mul_left]
      unfold w
      rw [smoothHistoryLaw_total,one_mul]
    _ ≤ _ := add_le_add_left (mul_le_mul_left' hBad _) _

#print axioms actual_history_sharp_exception_mixture
end
end QuantitativePratt
