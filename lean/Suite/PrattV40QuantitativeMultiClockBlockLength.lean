import Suite.PrattV40QuantitativeMultiClock
import Suite.PrattV40QuantitativeSieveScales
import Mathlib.Data.Complex.Exponential

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators
noncomputable section

/-- The manuscript's actual number of groups, maximum interval scale,
and whole-block length; eventual n₀ is uniform over μ. -/
theorem actual_multi_literal_clock_block_length :
    ∀ᶠ n : ℝ in atTop, ∀ μ : ℝ, 1/2 ≤ μ → μ ≤ Real.sqrt (Real.log n) →
      let k := ⌈μ⌉₊
      let nk := (1000:ℝ)^(k-1)*n
      let N := ⌈4*nk/μ⌉₊
      let s := ⌈10*Real.log n/μ⌉₊
      let J := ⌊Real.log n/μ⌋₊
      Real.log nk ≤ (5/4)*Real.log n ∧ (N+s+J:ℕ) < n^2 := by
  have hlog := Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (max 16 (16*(Real.log 1000)^2)))
  filter_upwards [eventually_ge_atTop (100:ℝ),hlog] with n hn hLg
  intro μ hm hM k nk N s J
  have hμ : 0 < μ := by linarith
  have hn' : 0 < n := by linarith
  have nk' : 0 < nk := by dsimp [nk]; positivity
  have hk0 : 0 < k := by
    have hh := Nat.le_ceil μ
    by_contra! hz
    have hzero : k = 0 := by omega
    change μ ≤ (k:ℝ) at hh
    rw [hzero,Nat.cast_zero] at hh
    linarith
  have hk : ((k-1:ℕ):ℝ) ≤ Real.sqrt (Real.log n) := by
    have h' := Nat.ceil_lt_add_one hμ.le
    change (k:ℝ) < μ+1 at h'
    rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
    linarith
  have hnk := original_many_group_log_scale n (k-1) hn' hk
    ((le_max_right _ _).trans hLg)
  refine ⟨hnk,?_⟩
  have hN : (N:ℝ) ≤ 8*nk+1 := (source_multi_prefix_window_length nk μ hm nk'.le).2
  have hSJ : (s:ℝ)+(J:ℝ) ≤ 22*Real.log n+1 := by
    have hL : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
    have hS : (s:ℝ) ≤ 10*Real.log n/μ+1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hJ : (J:ℝ) ≤ Real.log n/μ := Nat.floor_le (by positivity)
    have h1 : 10*Real.log n/μ ≤ 20*Real.log n := (div_le_iff₀ hμ).mpr (by nlinarith)
    have h2 : Real.log n/μ ≤ 2*Real.log n := (div_le_iff₀ hμ).mpr (by nlinarith)
    linarith
  have hl16 : 16 ≤ Real.log n := (le_max_left _ _).trans hLg
  have h8 : (16:ℝ) ≤ Real.exp ((3/4)*Real.log n) := by
    have he := Real.quadratic_le_exp_of_nonneg (show 0 ≤ (3/4)*Real.log n by linarith)
    have hq : (12:ℝ)^2 ≤ ((3/4)*Real.log n)^2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) _
    nlinarith
  have hpow : 8*nk ≤ n^2/2 := by
    have he := Real.exp_le_exp.mpr hnk
    rw [Real.exp_log nk'] at he
    have hProd : Real.exp ((5/4)*Real.log n)*Real.exp ((3/4)*Real.log n) = n^2 := by
      rw [← Real.exp_add,show (5/4:ℝ)*Real.log n+(3/4)*Real.log n = (2:ℕ)*Real.log n by push_cast; ring,
        Real.exp_nat_mul,Real.exp_log hn']
    have hhh := mul_le_mul he h8 (by positivity : (0:ℝ)≤16) (Real.exp_nonneg _)
    rw [hProd] at hhh
    linarith
  have hLogN := Real.log_le_sub_one_of_pos hn'
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hn hn'.le]

#print axioms actual_multi_literal_clock_block_length
end
end QuantitativePratt

