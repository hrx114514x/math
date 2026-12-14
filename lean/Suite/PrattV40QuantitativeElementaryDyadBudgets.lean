import Suite.PrattV40QuantitativeElementaryDyadCounts
import Suite.PrattV40QuantitativeMultiReciprocalElementary

namespace QuantitativePratt
open Filter
noncomputable section

theorem source_elementary_interval_budget_conversion (v ni : ℝ) (N : ℕ)
    (hv : 0 < v) (hi : 0 < ni) (h1 : v ≤ Real.log ni) (h2 : Real.log ni ≤ (5/4)*v)
    (hlo : (11/25)*ni ≤ (N:ℝ)*Real.log ni)
    (hhi : (7/5)*ni ≥ (N:ℝ)*Real.log ni) :
    ni ≤ 3*v*N ∧ (N:ℝ)*v ≤ 2*ni ∧
      (11/200)*ni ≤ (((N+7)/8:ℕ):ℝ)*Real.log ni := by
  have hn : 0 ≤ (N:ℝ) := by positivity
  have H1 := mul_le_mul_of_nonneg_left h1 hn
  have H2 := mul_le_mul_of_nonneg_left h2 hn
  have hl : 0 ≤ Real.log ni := hv.le.trans h1
  have hc : (N:ℝ) ≤ 8*(((N+7)/8:ℕ):ℝ) := by
    exact_mod_cast (show N ≤ 8*((N+7)/8) by omega)
  have H3 := mul_le_mul_of_nonneg_right hc hl
  exact ⟨by nlinarith,by nlinarith,by nlinarith⟩

theorem source_actual_elementary_interval_uniform :
    ∀ᶠ n : ℕ in atTop, ∀ (v : ℝ) (s : ℕ), n ≤ s → 0 < v → v ≤ Real.log s →
      Real.log s ≤ (5/4)*v →
      let T := Pratt.prattSparsePrimeDyad s
      (s:ℝ) ≤ 3*v*T.card ∧ (T.card:ℝ)*v ≤ 2*s ∧
        (11/200)*(s:ℝ) ≤ (((T.card+7)/8:ℕ):ℝ)*Real.log s := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 source_sparse_dyad_elementary_counts
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (1:ℕ)] with n hn hn1
  intro v s hns hv hvL hLog T
  have H := hN s (hn.trans hns)
  exact source_elementary_interval_budget_conversion v s T.card hv
    (by exact_mod_cast (hn1.trans hns)) hvL hLog H.1 H.2

#print axioms source_actual_elementary_interval_uniform
end
end QuantitativePratt
