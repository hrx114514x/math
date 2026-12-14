import Suite.PrattV40QuantitativeLowStateCount
import Suite.PrattV40QuantitativeActualGeometricGainFromMulti
import Suite.PrattResumeWholePrefixChebyshev

namespace QuantitativePratt
open Classical
open scoped BigOperators
noncomputable section

theorem source_cutoff_actual_state_count (T : ℕ) (hT : 2≤T)
    (P : Finset ℕ) (hP : ∀ p∈P,p.Prime) [Fintype (Pratt.PrattFKLState P)]
    (hExact : sourceAllPrimesThrough P T) :
    (Fintype.card (Pratt.PrattFKLState P):ℝ)≤Real.exp (5*(T:ℝ)) := by
  have eP : P=Pratt.prattActualPrimePrefix T := by
    ext p
    simp only [Pratt.prattActualPrimePrefix,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
    constructor
    · intro hp
      obtain ⟨hPrime,hle⟩:=(hExact p).mp hp
      exact ⟨by exact_mod_cast hle,hPrime⟩
    · rintro ⟨hle,hPrime⟩
      exact (hExact p).mpr ⟨hPrime,by exact_mod_cast hle⟩
  have hCount := Pratt.pratt_actual_prime_prefix_chebyshev T hT
  rw [←eP] at hCount
  have hlog : 0<Real.log T := Real.log_pos (by exact_mod_cast (show 1<T by omega))
  have h4 : Real.log 4≤(3/2:ℝ) := by
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9]
  have hCount' : (P.card:ℝ)*Real.log T≤5*(T:ℝ) :=
    ((le_div_iff₀ hlog).mp hCount).trans (by nlinarith [Nat.cast_nonneg (α:=ℝ) T])
  have hCard := actual_low_state_count_explicit P hP T (fun p hp=>by exact_mod_cast ((hExact p).mp hp).2)
  calc
    _ ≤ (T:ℝ)^P.card := by exact_mod_cast hCard
    _ = Real.exp ((P.card:ℝ)*Real.log T) := by
      rw [←Real.rpow_natCast,Real.rpow_def_of_pos (show (0:ℝ)<T by exact_mod_cast (show 0<T by omega)),mul_comm]
    _ ≤ _ := Real.exp_le_exp.mpr hCount'

#print axioms source_cutoff_actual_state_count
end
end QuantitativePratt
