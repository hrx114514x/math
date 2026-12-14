import Suite.PrattResumePrimeDyadElementaryLower
import Mathlib.Data.Nat.Choose.Factorization

namespace Pratt
open scoped BigOperators
open Classical
noncomputable section
set_option maxHeartbeats 4000000

/-- Matching elementary upper for the original dyad sample count.
Every prime in (M,2M] divides the central binomial coefficient,
and their product has log at least #primes·log M. -/
theorem pratt_seed_prime_dyad_upper (M : ℕ) (hM : 2≤M) :
    ((prattSparsePrimeDyad M).card:ℝ)≤(M:ℝ)*Real.log 4/Real.log (M:ℝ) := by
  let S := prattSparsePrimeDyad M
  have hM0 : 0<M := by omega
  have hM' : (1:ℝ)<M := by exact_mod_cast (show 1<M by omega)
  have hLog : 0<Real.log (M:ℝ) := Real.log_pos hM'
  have hP (p : ℕ) (hp : p∈S) : p.Prime ∧ M<p ∧ p≤2*M := by
    obtain ⟨H,hP⟩ := Finset.mem_filter.mp hp
    exact ⟨hP,(Finset.mem_Ioc.mp H).1,(Finset.mem_Ioc.mp H).2⟩
  have hd (p : ℕ) (hp : p∈S) : p∣M.centralBinom := by
    obtain ⟨hpP,hpM,hp2M⟩ := hP p hp
    have hC : (M.centralBinom).factorization p = ((2*M).factorial).factorization p := by
      unfold Nat.centralBinom
      rw [Nat.choose_eq_factorial_div_factorial (show M≤2*M by omega)]
      rw [Nat.factorization_div (Nat.factorial_mul_factorial_dvd_factorial (show M≤2*M by omega))]
      simp only [Finsupp.coe_tsub,Pi.sub_apply]
      rw [show 2*M-M=M by omega,Nat.factorization_mul M.factorial_ne_zero M.factorial_ne_zero,
        Finsupp.coe_add,Pi.add_apply,Nat.factorization_factorial_eq_zero_of_lt hpM,zero_add,Nat.sub_zero]
    apply (hpP.dvd_iff_one_le_factorization M.centralBinom_pos.ne').mpr
    rw [hC]
    exact (hpP.dvd_iff_one_le_factorization (Nat.factorial_ne_zero _)).mp (Nat.dvd_factorial hpP.pos hp2M)
  have hProd : (∏ p∈S,p)∣M.centralBinom := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hP p hp).1 (hP q hq).1).mpr hpq)
    · exact hd
  have hC4 : M.centralBinom ≤ 4^M := by
    have H := (Nat.choose_le_two_pow (2*M) M (by omega)).le
    rw [Nat.pow_mul] at H
    exact H
  have hLe : (∏ p∈S,p)≤4^M := (Nat.le_of_dvd M.centralBinom_pos hProd).trans hC4
  have hPos : 0<∏ p∈S,p := Finset.prod_pos (fun p hp=>(hP p hp).1.pos)
  have H := Real.log_le_log (by exact_mod_cast hPos : 0<((∏ p∈S,p:ℕ):ℝ))
    (by exact_mod_cast hLe : ((∏ p∈S,p:ℕ):ℝ)≤(4:ℝ)^M)
  rw [Nat.cast_prod,Real.log_prod S (fun p : ℕ => (p:ℝ)) (fun p hp=>by change (p:ℝ) ≠ 0; exact_mod_cast (hP p hp).1.ne_zero),Real.log_pow] at H
  apply (le_div_iff₀ hLog).mpr
  have HS : (∑ _p ∈ S, Real.log (M:ℝ)) ≤ ∑ p ∈ S, Real.log (p:ℝ) := Finset.sum_le_sum (s:=S) (fun p hp=>
    Real.log_le_log (by exact_mod_cast hM0 : (0:ℝ)<M) (by exact_mod_cast (hP p hp).2.1.le))
  rw [Finset.sum_const,nsmul_eq_mul] at HS
  exact HS.trans H

#print axioms pratt_seed_prime_dyad_upper
end
end Pratt

