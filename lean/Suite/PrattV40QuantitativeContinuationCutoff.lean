import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace QuantitativePratt
open scoped BigOperators
noncomputable section

def highPrimeCost (cut : ℝ) (m : ℕ) : ℝ :=
  ∑ p ∈ m.primeFactors.filter (fun p : ℕ => cut < (p:ℝ)),
    (m.factorization p : ℝ) * Real.log p

theorem highPrimeCost_nonneg (cut : ℝ) (m : ℕ) : 0 ≤ highPrimeCost cut m := by
  apply Finset.sum_nonneg
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hprime.one_lt.le))

theorem log_le_highPrimeCost (cut : ℝ) (m p : ℕ)
    (hm : m ≠ 0) (hp : p.Prime) (hd : p ∣ m) (hc : cut < (p:ℝ)) :
    Real.log p ≤ highPrimeCost cut m := by
  have hp' : p ∈ m.primeFactors.filter (fun p : ℕ => cut < (p:ℝ)) :=
    Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,hm⟩,hc⟩
  have h1 : (1 : ℝ) ≤ m.factorization p := by
    exact_mod_cast hp.factorization_pos_of_dvd hm hd
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  calc
    _ ≤ (m.factorization p : ℝ) * Real.log p := by
      have hh := mul_le_mul_of_nonneg_right h1 hlog
      rwa [one_mul] at hh
    _ ≤ _ := by
      unfold highPrimeCost
      apply Finset.single_le_sum (f := fun q : ℕ => (m.factorization q : ℝ) * Real.log q) _ hp'
      intro q hq
      have hq' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hq'.one_lt.le))

/-- Literal large-prime exclusion for the virtual continuation in source §5.
It applies to arbitrary finite paths, with repetitions represented as positions. -/
theorem light_continuation_all_multipliers_low {ι : Type*} (W : Finset ι)
    (m : ι → ℕ) (n cut eta : ℝ) (hn : 1 < n) (hcut : cut ≤ Real.sqrt n)
    (heta : eta ≤ 1/2) (hm : ∀ i ∈ W, m i ≠ 0)
    (hbudget : (∑ i ∈ W, highPrimeCost cut (m i)) ≤ eta * Real.log n) :
    ∀ i ∈ W, ∀ p, p.Prime → p ∣ m i → (p : ℝ) ≤ Real.sqrt n := by
  intro i hi p hp hd
  by_contra! h
  have hp' := log_le_highPrimeCost cut (m i) p (hm i hi) hp hd (hcut.trans_lt h)
  have hterm := Finset.single_le_sum (f := fun j => highPrimeCost cut (m j))
    (fun j _ => highPrimeCost_nonneg cut (m j)) hi
  have hroot : 0 < Real.sqrt n := by positivity
  have hlog := Real.log_lt_log hroot h
  have hcap := mul_le_mul_of_nonneg_right heta (Real.log_nonneg hn.le)
  rw [Real.log_sqrt (by positivity : 0 ≤ n)] at hlog
  linarith

#print axioms highPrimeCost_nonneg
#print axioms log_le_highPrimeCost
#print axioms light_continuation_all_multipliers_low
end
end QuantitativePratt
