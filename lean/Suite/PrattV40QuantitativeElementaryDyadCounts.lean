import Suite.PrattResumePrimeDyadLogMass046
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Complex.ExponentialBounds

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators
noncomputable section

/-- The full product in the true dyadic target interval divides the
central binomial coefficient, strengthening a coarse primorial cap. -/
theorem source_sparse_dyad_product_dvd_central (n : ℕ) :
    (∏ p ∈ Pratt.prattSparsePrimeDyad n,p) ∣ n.centralBinom := by
  have h := primorial_add_dvd (m:=n) (n:=n) le_rfl
  rw [primorial_add] at h
  apply Nat.dvd_of_mul_dvd_mul_left (primorial_pos n)
  have he : (Finset.Ico (n+1) (n+n+1)).filter Nat.Prime = Pratt.prattSparsePrimeDyad n := by
    ext p
    simp only [Pratt.prattSparsePrimeDyad,Finset.mem_filter,Finset.mem_Ioc,Finset.mem_Ico,two_mul]
    refine and_congr ?_ Iff.rfl
    omega
  rw [he] at h
  simpa only [Nat.centralBinom,two_mul] using h

theorem source_sparse_dyad_log_upper (n : ℕ) :
    (∑ p ∈ Pratt.prattSparsePrimeDyad n, Real.log (p:ℝ)) ≤ Real.log 4 * n := by
  have hD := source_sparse_dyad_product_dvd_central n
  have hC := Nat.le_of_dvd (Nat.centralBinom_pos n) hD
  have hC' : n.centralBinom ≤ 4^n := by
    calc
      _ ≤ ∑ k ∈ Finset.range (2*n+1),(2*n).choose k :=
        Finset.single_le_sum (fun k _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : n < 2*n+1))
      _ = 4^n := by rw [Nat.sum_range_choose,pow_mul]; rfl
  have hPos (p : ℕ) (hp : p ∈ Pratt.prattSparsePrimeDyad n) : (0:ℝ)<p := by
    have hp' := (Finset.mem_filter.mp hp).2
    exact_mod_cast hp'.pos
  rw [← Real.log_prod (Pratt.prattSparsePrimeDyad n) (fun p : ℕ => (p:ℝ)) (fun p hp => (hPos p hp).ne')]
  have h0 : (0:ℝ) < ∏ p∈Pratt.prattSparsePrimeDyad n,(p:ℝ) :=
    Finset.prod_pos hPos
  have hle := Real.log_le_log h0 (show (∏ p∈Pratt.prattSparsePrimeDyad n,(p:ℝ)) ≤ (4:ℝ)^n by
    rw [← Nat.cast_prod]
    exact_mod_cast hC.trans hC')
  simpa [Real.log_pow,mul_comm] using hle

/-- Elementary interval count replacing the only use of PNT in the
literal multiscale clock estimates. -/
theorem source_sparse_dyad_elementary_counts :
    ∀ᶠ n : ℕ in atTop, (11/25:ℝ)*(n:ℝ) ≤ (Pratt.prattSparsePrimeDyad n).card*Real.log n ∧
        ((Pratt.prattSparsePrimeDyad n).card:ℝ)*Real.log n ≤ (7/5:ℝ)*(n:ℝ) := by
  have hc := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hlarge := Real.tendsto_log_atTop.comp hc
  filter_upwards [Pratt.pratt_prime_dyad_log_mass_046, eventually_ge_atTop (2:ℕ),
    hlarge.eventually (eventually_ge_atTop (22*Real.log 2))] with n hn hn2 hlog
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let T := Pratt.prattSparsePrimeDyad n
  have hup : (∑ p∈T, Real.log (p:ℝ)) ≤ (T.card:ℝ)*(Real.log 2+Real.log n) := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro p hp
    have hpn := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1)
    rw [← Real.log_mul (by norm_num) hn0.ne']
    exact Real.log_le_log (by exact_mod_cast (Finset.mem_filter.mp hp).2.pos) (by exact_mod_cast hpn.2)
  have hlo : (T.card:ℝ)*Real.log n ≤ ∑ p ∈ T,Real.log (p:ℝ) := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum (fun p hp => Real.log_le_log hn0 (by
      exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1.le))
  have he : Real.log 4 ≤ 7/5 := by
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9]
  refine ⟨?_, hlo.trans ((source_sparse_dyad_log_upper n).trans (mul_le_mul_of_nonneg_right he hn0.le))⟩
  change 22*Real.log 2 ≤ Real.log n at hlog
  have H := mul_le_mul_of_nonneg_left hlog (show (0:ℝ) ≤ T.card by positivity)
  change (23/50:ℝ)*(n:ℝ) ≤ ∑ p∈T, Real.log (p:ℝ) at hn
  change (11/25:ℝ)*(n:ℝ) ≤ (T.card:ℝ)*Real.log n
  nlinarith only [hn,hup,H]

#print axioms source_sparse_dyad_product_dvd_central
#print axioms source_sparse_dyad_elementary_counts
end
end QuantitativePratt
