import Suite.PrattV14SieveActualDensity
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Bounds

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 750000

/-- Chebyshev's elementary central-binomial dyad bound, proved with
    distinct prime divisors rather than an imported prime asymptotic. -/
theorem prime_dyad_log_mass (S : Finset ℕ) (n : ℕ) (hn : 0<n)
    (hS : ∀ p∈S,p.Prime ∧ n<p ∧ p≤2*n) :
    (∑ p∈S,Real.log p) ≤ (2*(n:ℝ))*Real.log 2 := by
  have hd : (∏ p∈S,p) ∣ Nat.choose (n+n) n := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro p hp q hq hne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS p hp).1 (hS q hq).1).mpr hne)
    · intro p hp
      exact ((hS p hp).1).dvd_choose_add (hS p hp).2.1 (hS p hp).2.1
        (by simpa [two_mul] using (hS p hp).2.2)
  have hch : 0<Nat.choose (n+n) n := Nat.choose_pos (Nat.le_add_left _ _)
  have hpow := (Nat.choose_le_two_pow (n+n) n (by positivity)).le
  have hprod : 0<∏ p∈S,p := Finset.prod_pos (fun p hp=>(hS p hp).1.pos)
  have H := (Nat.le_of_dvd hch hd).trans hpow
  have HH : (∑ p∈S,Real.log p)= Real.log ((∏ p∈S,p):ℕ) := by
    rw [Nat.cast_prod,Real.log_prod]
    intro p hp
    exact_mod_cast (hS p hp).1.ne_zero
  rw [HH]
  calc
    _ ≤ Real.log ((2^(n+n):ℕ):ℝ) :=
      Real.log_le_log (by exact_mod_cast hprod) (by exact_mod_cast H)
    _ = _ := by rw [Nat.cast_pow,Real.log_pow,Nat.cast_add]; push_cast; ring

theorem prime_dyad_reciprocal_mass (S : Finset ℕ) (n : ℕ) (hn : 2≤n)
    (hS : ∀ p∈S,p.Prime ∧ n<p ∧ p≤2*n) :
    (∑ p∈S,(p:ℝ)⁻¹) ≤ 2*Real.log 2/Real.log n := by
  have pn : (0:ℝ)<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have hlog : 0<Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1<n))
  have Hcard : (S.card:ℝ)*Real.log n ≤ 2*(n:ℝ)*Real.log 2 := by
    calc
      _ = ∑ p∈S,Real.log (n:ℝ) := by simp [nsmul_eq_mul]
      _ ≤ ∑ p∈S,Real.log p := by
        apply Finset.sum_le_sum
        intro p hp
        exact Real.log_le_log pn (by exact_mod_cast (hS p hp).2.1.le)
      _ ≤ _ := prime_dyad_log_mass S n (by omega) hS
  have Hrec : (∑ p∈S,(p:ℝ)⁻¹) ≤ (S.card:ℝ)/(n:ℝ) := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ ∑ p∈S,(n:ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro p hp
        rw [← one_div,← one_div]
        exact div_le_div_of_nonneg_left (by norm_num) pn (by exact_mod_cast (hS p hp).2.1.le)
      _ = _ := by simp [nsmul_eq_mul]
  apply Hrec.trans
  apply (le_div_iff₀ hlog).mpr
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ pn).mpr (by nlinarith [Hcard])

#print axioms prime_dyad_log_mass
#print axioms prime_dyad_reciprocal_mass
end
end Pratt
