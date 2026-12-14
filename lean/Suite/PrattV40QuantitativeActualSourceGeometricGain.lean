import Suite.PrattV40QuantitativeActualSourceMultiRowGap
import Suite.PrattV40QuantitativeActualGeometricGainFromMulti

namespace QuantitativePratt
open Classical
open scoped BigOperators ENNReal
noncomputable section

/-- The literal Section 6 theorem, with all finite-scale row
estimates discharged and no prime number theorem premise. -/
theorem actual_source_geometric_gain :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∃ A₀ : ℝ, 2 ≤ A₀ ∧
    ∀ j (y : ℝ) (P : Finset ℕ) (hP : ∀ p ∈ P,p.Prime) (h : ℕ)
      (b : Pratt.PrattFKLState P),
      sourceAllPrimesThrough P y → prattStageCap A₀ j ≤ y → prattStageCap A₀ j ≤ h →
      (∑' t : SmoothHistory P hP h b,
        if sourceWordDeficient (prattStageCap A₀ j) ((1+ρ)^j/2) h (smoothHistoryWord hP h b t)
        then smoothHistoryWeight hP h b t else 0) ≤ ENNReal.ofReal (Real.exp (-((h:ℝ)/prattStageCap A₀ j))) := by
  exact actual_source_geometric_gain_from_multi (1/1000) (1/67108864)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (actual_source_multi_row_gap (1/1000) (by norm_num) (by norm_num) (by norm_num))

#print axioms actual_source_geometric_gain
end
end QuantitativePratt
