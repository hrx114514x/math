import Suite.PrattV40QuantitativeSourceTargetPrimeInterval
import Suite.PrattV40QuantitativeElementaryDyadBudgets
import Suite.PrattV40QuantitativeMultiClockBlockLength

namespace QuantitativePratt
open Filter
open scoped BigOperators
noncomputable section

theorem source_target_interval_eq_sparse_dyad (n i : ℕ) :
    sourceTargetPrimeInterval n i = Pratt.prattSparsePrimeDyad (1000^i*n) := by
  ext p
  rw [mem_sourceTargetPrimeInterval]
  simp only [Pratt.prattSparsePrimeDyad,Finset.mem_filter,Finset.mem_Ioc]
  tauto

theorem source_multi_actual_interval_budgets :
    ∀ᶠ n : ℕ in atTop, ∀ (μ : ℝ), 1/2 ≤ μ → μ ≤ Real.sqrt (Real.log n) →
      let k := ⌈μ⌉₊
      let ni := fun i : ℕ => (1000:ℕ)^i*n
      ∀ i < k,
      let T := sourceTargetPrimeInterval n i
      (ni i:ℝ) ≤ 3*Real.log n*T.card ∧ (T.card:ℝ)*Real.log n ≤ 2*(ni i:ℝ) ∧
        (11/200)*(ni i:ℝ) ≤ (((T.card+7)/8:ℕ):ℝ)*Real.log (ni i) := by
  have hnR := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [source_actual_elementary_interval_uniform,
    hnR.eventually actual_multi_literal_clock_block_length,eventually_ge_atTop (2:ℕ)] with n hC hK hn
  intro μ hμ hm k ni i hi T
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0 < n by omega)
  have hV : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hle (j : ℕ) : n ≤ ni j := by
    have H : 1 ≤ (1000:ℕ)^j := one_le_pow₀ (by norm_num)
    exact (one_mul n).symm.le.trans (Nat.mul_le_mul_right _ H)
  have hni (j : ℕ) : (0:ℝ) < ni j := by exact_mod_cast (show 0 < ni j by have H := hle j; omega)
  have htop := (hK μ hμ hm).1
  have Hneq : ((ni (k-1):ℕ):ℝ) = (1000:ℝ)^(k-1)*n := by dsimp [ni]; push_cast; rfl
  rw [← Hneq] at htop
  have hM : ni i ≤ ni (k-1) := Nat.mul_le_mul_right _ (pow_le_pow_right₀ (by norm_num) (by omega))
  have hM' : (ni i:ℝ) ≤ (ni (k-1):ℝ) := by exact_mod_cast hM
  have hLog : Real.log (ni i) ≤ (5/4)*Real.log n := (Real.log_le_log (hni i) hM').trans htop
  have hL : (n:ℝ) ≤ ni i := by exact_mod_cast hle i
  have H := hC (Real.log n) (ni i) (hle i) hV (Real.log_le_log hn0 hL) hLog
  dsimp only [T]
  rw [source_target_interval_eq_sparse_dyad]
  exact H

#print axioms source_multi_actual_interval_budgets
end
end QuantitativePratt
